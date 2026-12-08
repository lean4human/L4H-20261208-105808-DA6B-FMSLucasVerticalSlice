# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Fiebig–Mbirika–Spilker Question 5.5 on Vertical Slices of Companion Lucas Sequences

## Original statement

    Let $V_n=V_n(p,1)$ be the companion Lucas sequence defined by
    
    $$
    V_0=2,\qquad V_1=p,\qquad V_{n+2}=pV_{n+1}-V_n\quad(n\ge 0).
    $$
    
    Let $P=\pi_V(m)$ be its least positive period modulo $m$. Arrange one period on a circle with position $0$ at the top. A vertical slice means that all pairs reflected across one axis have sum zero modulo $m$. Since $V_{(-j)\bmod P}\equiv V_j\pmod m$, reflection $j\mapsto (s-j)\bmod P$ gives the following shift formulation, with nonnegative integer indices and $s=0$ allowed.
    
    $$
    \exists\,0\le s<P\quad\forall n\ge 0,\quad V_n+V_{n+s}\equiv 0\pmod m.
    $$
    
    In the range of Question 5.5, prove that a vertical slice exists if and only if the following two consecutive residues occur.
    
    $$
    \exists\,0\le s<P,\quad V_s\equiv-2\pmod m\quad\text{and}\quad V_{s+1}\equiv-p\pmod m.
    $$

## Source or original work

    Morgan Fiebig, aBa Mbirika and Jürgen Spilker, Period patterns, entry points, and orders in the Lucas sequences: theory and applications, arXiv:2408.14632v2 (25 December 2024). §5, Question 5.5, printed and PDF pp. 32–33, including Figure 5 on p. 33. See Remark 4.12 and Theorem 4.11 on p. 31.

## Definitions and assumptions

    Let $m>2$ be an integer and take $p\in\mathbb{Z}$ with $|p|>2$, the nondegenerate range for $q=1$ in Convention 2.2. The period $P$ is the least positive integer $r$ such that $V_r\equiv V_0\pmod m$ and $V_{r+1}\equiv V_1\pmod m$. The entry point $e_V(m)$, when it exists, is the least positive integer $e$ with $V_e\equiv 0\pmod m$. Assume either that $e_V(m)$ is undefined or that it exists and $P\ne 4e_V(m)$, so the order $\omega_V(m)=P/e_V(m)$ differs from $4$ whenever defined.
