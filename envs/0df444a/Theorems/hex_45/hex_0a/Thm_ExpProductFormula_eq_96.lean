-- Prove2me | Theorems.hex_45.hex_0a.Thm_ExpProductFormula_eq_96
-- name    : ExpProductFormula.eq_96
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:49.734633+00:00
-- url     : https://prove2.me/theorems/450a3554-60c2-5809-a440-8c2c1091cefa
-- title:
--   Eq. (96): df(A)/dA = (f(A) − f(A − δ_A))/δ_A = δ_{f(A)}/δ_A for analytic f
-- statement:
--   Let $\mathbb A$ be a complete normed algebra over $\Bbbk=\mathbb R$ or $\mathbb C$, $A\in\mathbb A$, and $f(X)=\sum_na_nX^n$ with radius of convergence larger than $\|A\|$ (some $r>\|A\|$ with $\sum|a_n|r^n<\infty$). Let $D=\sum_na_n\sum_{j=1}^nL_A^{j-1}(L_A-\delta_A)^{n-j}$. (a) $D$ is the Fréchet derivative of $f$ at $A$; (b) $\delta_AD=f(L_A)-f(L_A-\delta_A)$; (c) $f(L_A)-f(L_A-\delta_A)=\delta_{f(A)}$. So $D$ is the quotient $(f(A)-f(A-\delta_A))/\delta_A=\delta_{f(A)}/\delta_A$ with $\delta_A$ cancelled.
--
--   Differences from the source:
--   - generalization: c-numbers and operators (scalars unspecified) → elements of any complete normed algebra over 𝕜 = ℝ or ℂ (RCLike 𝕜), hyperoperators as continuous 𝕜-linear maps 𝔸 →L[𝕜] 𝔸; reason: specializes to real or complex matrices and bounded operators; derivatives are 𝕜-Fréchet derivatives
--   - encoding: an operator A inside a hyperoperator expression (e.g. 2A − δ_A, (A − δ_A)^n) → left multiplication L_A = lmul A : 𝔸 →L 𝔸 (so A − δ_A is right multiplication R_A); δ_A = ad A = L_A − R_A; reason: Sect. 5 convention (p. 11: hyperoperators act on dA); no instance changes
--   - reading: analytic f defined by the Taylor expansion (80) → power series with radius of convergence > ‖A‖; reason: the derivative at A needs convergence on a neighbourhood of A
--   - encoding: the quotient by δ_A → the cancelled divided difference D with δ_A D = f(L_A) − f(L_A − δ_A); reason: as in Eqs. (94)–(95)
-- source:
--   Hatano and Suzuki, Finding Exponential Product Formulas of Higher Orders, arXiv:math-ph/0506007v1, Eq. (96), p. 13

import Mathlib
import Definitions.hex_b2.hex_a9.Def_ExpProductFormula_Hyper

set_option autoImplicit false

namespace ExpProductFormula

/-- Eq. (96) (arXiv:math-ph/0506007v1, p. 13). Let `𝔸` be a complete normed algebra over
`𝕜 = ℝ` or `ℂ`, `L_A` left multiplication and `δ_A = [A, ·]`, and let `f(X) = ∑ aₙXⁿ` (Eq. (80))
have radius of convergence larger than `‖A‖` (there is `r > ‖A‖` with `∑ |aₙ| rⁿ < ∞`). Then
the operator differential `df(A)/dA = (f(A) − f(A − δ_A))/δ_A = δ_{f(A)}/δ_A` is the hyperoperator
`D = ∑ₙ aₙ ∑_{j=1}^{n} L_A^{j−1} (L_A − δ_A)^{n−j}` (the cancelled divided difference of `f`):
(a) `f` has Fréchet derivative `D` at `A`;
(b) `δ_A D = f(L_A) − f(L_A − δ_A)`, and
(c) `f(L_A) − f(L_A − δ_A) = δ_{f(A)}`. -/
theorem eq_96 {𝕜 𝔸 : Type*} [RCLike 𝕜] [NormedRing 𝔸] [NormedAlgebra 𝕜 𝔸] [CompleteSpace 𝔸]
    (A : 𝔸) (a : ℕ → 𝕜) (ha : ∃ r : ℝ, ‖A‖ < r ∧ Summable (fun n => ‖a n‖ * r ^ n)) :
    HasFDerivAt (powSeries 𝕜 a)
      (∑' n : ℕ, a n • ∑ j ∈ Finset.range n, lmul 𝕜 A ^ j * (lmul 𝕜 A - ad 𝕜 A) ^ (n - 1 - j))
      A ∧
    ad 𝕜 A *
        (∑' n : ℕ, a n • ∑ j ∈ Finset.range n, lmul 𝕜 A ^ j * (lmul 𝕜 A - ad 𝕜 A) ^ (n - 1 - j)) =
      powSeries 𝕜 a (lmul 𝕜 A) - powSeries 𝕜 a (lmul 𝕜 A - ad 𝕜 A) ∧
    powSeries 𝕜 a (lmul 𝕜 A) - powSeries 𝕜 a (lmul 𝕜 A - ad 𝕜 A) = ad 𝕜 (powSeries 𝕜 a A) := by sorry

end ExpProductFormula
