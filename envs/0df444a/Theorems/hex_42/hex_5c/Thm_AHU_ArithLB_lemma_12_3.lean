-- Prove2me | Theorems.hex_42.hex_5c.Thm_AHU_ArithLB_lemma_12_3
-- name    : AHU.ArithLB.lemma_12_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:55:35.166948+00:00
-- url     : https://prove2.me/theorems/425c657d-eb26-5056-bb10-f344281c9400
-- title:
--   Lemma 12.3 — a one-to-one parametrization $F^n\to F^r$ with polynomial inverse needs $r\ge n$ parameters
-- statement:
--   Let $F$ be a field and $M$ a one-to-one mapping of $F^n$ (coefficients) onto $F^r$ (parameters). If each component of $M^{-1}(d)$ is a polynomial function of the components of $d$ — i.e. there are polynomials $P_1,\dots,P_n\in F[d_1,\dots,d_r]$ with $M^{-1}(d)_i=P_i(d)$ for all $d\in F^r$ — then $r\ge n$.
--
--   Differences from the source:
--   - encoding: $n$-dimensional vector space $C^n$ and $r$-dimensional vector space $D^r$ → `Fin n → F` and `Fin r → F` over the chapter's field $F$; "one-to-one mapping onto" → a bijection (`Equiv`); reason: Lean convention; same instances.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Lemma 12.3, p. 443

import Mathlib

open MvPolynomial

namespace AHU.ArithLB

/-- **Lemma 12.3** (Aho–Hopcroft–Ullman 1974, p. 443). Let `M` be a one-to-one mapping from the
`n`-dimensional space `Cⁿ = Fⁿ` of coefficients onto the `r`-dimensional space `D^r = F^r` of
parameters. If each component of `M⁻¹(d)` is a polynomial function of the components of `d`,
then `r ≥ n`. -/
theorem lemma_12_3 {F : Type*} [Field F] {n r : ℕ} (M : (Fin n → F) ≃ (Fin r → F))
    (hpoly : ∃ P : Fin n → MvPolynomial (Fin r) F, ∀ (d : Fin r → F) (i : Fin n),
      M.symm d i = eval d (P i)) :
    n ≤ r := by sorry
