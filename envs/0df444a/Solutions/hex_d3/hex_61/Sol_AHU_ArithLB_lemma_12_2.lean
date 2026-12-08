-- Prove2me | solution 1 for AHU.ArithLB.lemma_12_2
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T15:17:03.83708+00:00
-- url     : https://prove2.me/submissions/b711a326-11fc-4879-87b4-90b4f3682411

import Mathlib

open MvPolynomial

/-- **Lemma 12.2** (Aho–Hopcroft–Ullman 1974, p. 442). Let `p_1, …, p_n` be `n` polynomials in
`x_1, …, x_r` over the field `F`. If `n > r`, there is a polynomial `g` in `n` variables whose
coefficients are not all zero such that `g(p_1, …, p_n)` is identically zero (as a polynomial,
hence as a function of the `x_i`). -/
theorem solution {F : Type*} [Field F] {n r : ℕ} (p : Fin n → MvPolynomial (Fin r) F)
    (h : r < n) :
    ∃ g : MvPolynomial (Fin n) F, g ≠ 0 ∧ aeval p g = 0 := by
  by_contra hcon
  push_neg at hcon
  have hai : AlgebraicIndependent F p := by
    rw [algebraicIndependent_iff]
    intro g hg
    by_contra hne
    exact hcon g hne hg
  have h1 := hai.lift_cardinalMk_le_trdeg
  simp only [MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fintype, Fintype.card_fin,
    Cardinal.lift_natCast, Nat.cast_le] at h1
  omega

