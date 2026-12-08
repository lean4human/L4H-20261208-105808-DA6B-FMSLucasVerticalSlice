-- trureturing-ref: 319003fd4fb142c40fd66dcc33ac1295944461b1
import Target
import D5.S1.Recurrence.LucasVerticalSlice

open D5.S1.Recurrence.LucasCompanion
open D5.S1.Recurrence.LucasVerticalSlice

private theorem lucasV_nat (m : ℕ) (p : ℤ) (n : ℕ) :
    FMSLucasVerticalSlice.V m p n = lucasV (p : ZMod m) 1 (n : ℤ) := by
  have h := lucasV_recurrence (p : ZMod m) 1
  induction n using Nat.twoStepInduction with
  | zero => simpa only [Nat.cast_zero, FMSLucasVerticalSlice.V] using h.1.symm
  | one => simpa only [Nat.cast_one, FMSLucasVerticalSlice.V] using h.2.1.symm
  | more n hn hn1 =>
      simpa only [Nat.cast_succ, add_assoc, show (1 : ℤ) + 1 = 2 by decide,
        Units.val_one, one_mul, FMSLucasVerticalSlice.V, hn, hn1] using (h.2.2 n).symm

private theorem lucasV_periodic_of_return (m : ℕ) (p : ℤ) (P : ℕ)
    (hP : FMSLucasVerticalSlice.IsPeriod m p P) :
    Function.Periodic (lucasV (p : ZMod m) 1) (P : ℤ) := by
  let v := lucasV (p : ZMod m) 1
  have hrec (n : ℤ) : v (n + 2) = (p : ZMod m) * v (n + 1) - v n := by
    simpa only [Units.val_one, one_mul] using (lucasV_recurrence (p : ZMod m) 1).2.2 n
  have hrecShift (n : ℤ) :
      v (n + 2 + P) = (p : ZMod m) * v (n + 1 + P) - v (n + P) := by
    rw [show n + 2 + (P : ℤ) = n + P + 2 by omega,
      show n + 1 + (P : ℤ) = n + P + 1 by omega]
    exact hrec (n + P)
  have hpair (n : ℤ) : v (n + P) = v n ∧ v (n + 1 + P) = v (n + 1) := by
    induction n using Int.induction_on with
    | zero =>
        have h0 := hP.2.1
        have h1 := hP.2.2.1
        rw [lucasV_nat, lucasV_nat] at h0 h1
        simpa [v, add_comm (P : ℤ) 1] using And.intro h0 h1
    | succ n ih =>
        refine ⟨ih.2, ?_⟩
        rw [show (n : ℤ) + 1 + 1 = n + 2 by omega, hrecShift, hrec, ih.1, ih.2]
    | pred n ih =>
        refine ⟨?_, ?_⟩
        · have h0 := hrecShift (-(n : ℤ) - 1)
          have h1 := hrec (-(n : ℤ) - 1)
          rw [show -(n : ℤ) - 1 + 2 = -↑n + 1 by omega,
              show -(n : ℤ) - 1 + 1 = -↑n by omega, ih.1, ih.2] at h0
          rw [show -(n : ℤ) - 1 + 2 = -↑n + 1 by omega,
              show -(n : ℤ) - 1 + 1 = -↑n by omega] at h1
          exact sub_right_inj.mp (h0.symm.trans h1)
        · simpa only [sub_add_cancel] using ih.1
  exact fun n => (hpair n).1

theorem wishpool_solution : wishpool_target_prop := by
  intro m p P _ _ hP _
  constructor
  · rintro ⟨s, hs, h⟩
    refine ⟨s, hs, ?_, ?_⟩
    · have h0 := h 0
      rw [zero_add, FMSLucasVerticalSlice.V] at h0
      exact eq_neg_of_add_eq_zero_right h0
    · have h1 := h 1
      rw [add_comm 1 s, FMSLucasVerticalSlice.V] at h1
      exact eq_neg_of_add_eq_zero_right h1
  · rintro ⟨s, _, h0, h1⟩
    rw [lucasV_nat] at h0 h1
    rw [Nat.cast_add, Nat.cast_one] at h1
    obtain ⟨t, ht⟩ := (verticalSlice_iff_two_traces (p : ZMod m) 1).mpr ⟨s, h0, h1⟩
    have hPpos : 0 < (P : ℤ) := by exact_mod_cast hP.1
    have hr₀ := Int.emod_nonneg t (ne_of_gt hPpos)
    have hrP := Int.emod_lt_of_pos t hPpos
    let r := (t % (P : ℤ)).toNat
    have hr : (r : ℤ) = t % (P : ℤ) := Int.toNat_of_nonneg hr₀
    refine ⟨r, ?_, fun n => ?_⟩
    · exact_mod_cast (hr.trans_lt hrP)
    · rw [lucasV_nat, lucasV_nat, Nat.cast_add]
      have hshift := ((lucasV_periodic_of_return m p P hP).int_mul (t / P)) (n + (r : ℤ))
      simp only [Int.cast_id] at hshift
      have he := Int.emod_add_ediv_mul t (P : ℤ)
      rw [show (n : ℤ) + r + (t / P) * P = n + t by omega] at hshift
      rw [← hshift]
      exact ht n
