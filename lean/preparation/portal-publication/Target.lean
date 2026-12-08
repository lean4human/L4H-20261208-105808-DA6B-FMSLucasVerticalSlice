import Mathlib.Data.ZMod.Basic

/-- The companion Lucas sequence with `q = 1`, reduced modulo `m`. -/
def FMSLucasVerticalSlice.V (m : ℕ) (p : ℤ) : ℕ → ZMod m
  | 0 => 2
  | 1 => p
  | n + 2 => (p : ZMod m) * V m p (n + 1) - V m p n

/-- The least positive return of the two initial residues. -/
def FMSLucasVerticalSlice.IsPeriod (m : ℕ) (p : ℤ) (P : ℕ) : Prop :=
  0 < P ∧ V m p P = V m p 0 ∧ V m p (P + 1) = V m p 1 ∧
    ∀ r : ℕ, 0 < r → V m p r = V m p 0 → V m p (r + 1) = V m p 1 → P ≤ r

/-- The first positive index at which the companion Lucas sequence vanishes. -/
def FMSLucasVerticalSlice.IsEntryPoint (m : ℕ) (p : ℤ) (e : ℕ) : Prop :=
  0 < e ∧ V m p e = 0 ∧ ∀ r : ℕ, 0 < r → V m p r = 0 → e ≤ r

/-- Question 5.5, using the two consecutive residues to characterize a vertical slice. -/
def wishpool_target_prop : Prop :=
  ∀ (m : ℕ) (p : ℤ) (P : ℕ),
    2 < m → 2 < p.natAbs → FMSLucasVerticalSlice.IsPeriod m p P →
    (∀ e : ℕ, FMSLucasVerticalSlice.IsEntryPoint m p e → P ≠ 4 * e) →
    ((∃ s : ℕ, s < P ∧ ∀ n : ℕ,
        FMSLucasVerticalSlice.V m p n + FMSLucasVerticalSlice.V m p (n + s) = 0) ↔
      ∃ s : ℕ, s < P ∧ FMSLucasVerticalSlice.V m p s = -2 ∧
        FMSLucasVerticalSlice.V m p (s + 1) = -(p : ZMod m))
