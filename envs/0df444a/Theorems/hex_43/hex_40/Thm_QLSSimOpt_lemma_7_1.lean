-- Prove2me | Theorems.hex_43.hex_40.Thm_QLSSimOpt_lemma_7_1
-- name    : QLSSimOpt.lemma_7_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:30:33.127252+00:00
-- url     : https://prove2.me/theorems/434063d6-a972-50fd-8c9b-9a7666f20998
-- title:
--   Lemma 7.1 — perturbation: B invertible, ‖B⁻¹‖ ≤ ‖A⁻¹‖/(1−ρ), solution norms within 1 ± ρ, normalized solutions within 2ρ
-- statement:
--   Let $A,B\in\mathbb C^{d\times d}$ with $A$ invertible, $b\in\mathbb C^d$ nonzero, $0\le\rho<1$ and $\|A^{-1}\|\|B-A\|\le\rho$ (operator 2-norm). Then $B$ is invertible, $\|B^{-1}\|\le\|A^{-1}\|/(1-\rho)$ (54), $\|A^{-1}b\|/(1+\rho)\le\|B^{-1}b\|\le\|A^{-1}b\|/(1-\rho)$ (55), and $\big\|B^{-1}b/\|B^{-1}b\|-A^{-1}b/\|A^{-1}b\|\big\|\le2\rho$ (56).
--
--   Differences from the source: none.
-- source:
--   Gao, Ji, Liu, Simultaneously Query-Optimal Quantum Linear-System Algorithm, arXiv:2609.33686v1, Lemma 7.1, p. 31

import Mathlib
import Definitions.hex_34.hex_dd.Def_QLSSimOpt_Basic

set_option autoImplicit false

open QAlgorithms Matrix
open scoped ComplexConjugate

namespace QLSSimOpt

/-- Lemma 7.1 (inverse, solution norm, and normalized solution), arXiv:2609.33686v1, p. 31. For
`A, B ∈ ℂ^{d×d}`, `A` invertible, `b ≠ 0`, `0 ≤ ρ < 1` and `‖A⁻¹‖‖B − A‖ ≤ ρ`: `B` is invertible,
`‖B⁻¹‖ ≤ ‖A⁻¹‖/(1 − ρ)` (54), `‖A⁻¹b‖/(1 + ρ) ≤ ‖B⁻¹b‖ ≤ ‖A⁻¹b‖/(1 − ρ)` (55), and
`‖B⁻¹b/‖B⁻¹b‖ − A⁻¹b/‖A⁻¹b‖‖ ≤ 2ρ` (56). -/
theorem lemma_7_1 (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ) (b : EuclideanSpace ℂ (Fin d)) (ρ : ℝ)
    (hA : IsUnit A) (hb : b ≠ 0) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (h : specNorm A⁻¹ * specNorm (B - A) ≤ ρ) :
    IsUnit B ∧ specNorm B⁻¹ ≤ specNorm A⁻¹ / (1 - ρ) ∧
    ‖act A⁻¹ b‖ / (1 + ρ) ≤ ‖act B⁻¹ b‖ ∧ ‖act B⁻¹ b‖ ≤ ‖act A⁻¹ b‖ / (1 - ρ) ∧
    ‖normalizedVec (act B⁻¹ b) - normalizedVec (act A⁻¹ b)‖ ≤ 2 * ρ := by sorry

end QLSSimOpt
