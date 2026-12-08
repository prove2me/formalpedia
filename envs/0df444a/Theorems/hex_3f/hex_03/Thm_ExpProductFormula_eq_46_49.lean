-- Prove2me | Theorems.hex_3f.hex_03.Thm_ExpProductFormula_eq_46_49
-- name    : ExpProductFormula.eq_46_49
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:30:57.539472+00:00
-- url     : https://prove2.me/theorems/3f03f7ec-ab40-5741-bad3-99560f035ae3
-- title:
--   Eqs. (46)–(49): S₆ with s₄ = 1/(4 − ⁵√4) is sixth order and S₈ with s₆ = 1/(4 − ⁷√4) is eighth order
-- statement:
--   For $A,B$ in a complete normed real algebra, $s_4=1/(4-\sqrt[5]4)$, $s_6=1/(4-\sqrt[7]4)$, $S_6(x)=S_4(s_4x)^2S_4((1-4s_4)x)S_4(s_4x)^2$, $S_8(x)=S_6(s_6x)^2S_6((1-4s_6)x)S_6(s_6x)^2$: (a) the expansion (46) of $S_6$ in terms of $S_2$; (b) $s_4$ is the only real root of $4s^5+(1-4s)^5=0$ with $0.373065827733272\le s_4<0.373065827733273$ (47), and $s_6$ the only real root of $4s^7+(1-4s)^7=0$ with $0.359584649349992\le s_6<0.359584649349993$ (49); (c) $S_6(x)=e^{x(A+B)}+O(x^7)$ and $S_8(x)=e^{x(A+B)}+O(x^9)$.
--
--   Differences from the source:
--   - reading: arbitrary operators A, B ("with some commutation relation [A, B] ≠ 0") → arbitrary elements of any complete normed algebra over ℝ (matrices of any size, bounded operators on a Banach space); no commutation hypothesis; reason: standing assumption p. 1: exp must be a convergent power series, so the operators are bounded; [A, B] ≠ 0 only says the operators need not commute, and every claim also holds for commuting A, B
--   - encoding: remainder inside the exponent, e^{X(x) + O(x^k)} → product form e^{X(x)} + O(x^k), as Asymptotics.IsBigO at 𝓝 0 against x^k; reason: X(x) → X(0) and exp is a local diffeomorphism near X(0) with locally Lipschitz inverse, so both forms are equivalent
--   - encoding: s₄ = 0.373065827733272···, s₆ = 0.359584649349992··· → half-open brackets of width 10⁻¹⁵; reason: truncated decimals
-- source:
--   Hatano and Suzuki, Finding Exponential Product Formulas of Higher Orders, arXiv:math-ph/0506007v1, Eqs. (46)–(49), p. 8

import Mathlib
import Definitions.hex_c0.hex_d6.Def_ExpProductFormula_Splitting

set_option autoImplicit false

open NormedSpace Filter Asymptotics Topology

namespace ExpProductFormula

/-- Eqs. (46)–(49) (arXiv:math-ph/0506007v1, p. 8). For `A, B` in a complete normed real algebra,
with `s₂ = 1/(4 − ∛4)`, `s₄ = 1/(4 − ⁵√4)`, `s₆ = 1/(4 − ⁷√4)`,
`S₆(x) = S₄(s₄x)² S₄((1 − 4s₄)x) S₄(s₄x)²` and `S₈(x) = S₆(s₆x)² S₆((1 − 4s₆)x) S₆(s₆x)²`:
(a) the expansion (46) of `S₆` in terms of `S₂`:
`S₆(x) = (S₂(s₄s₂x)² S₂(s₄(1−4s₂)x) S₂(s₄s₂x)²)² × S₂((1−4s₄)s₂x)² S₂((1−4s₄)(1−4s₂)x)
 S₂((1−4s₄)s₂x)² × (S₂(s₄s₂x)² S₂(s₄(1−4s₂)x) S₂(s₄s₂x)²)²`;
(b) `s₄` is the only real solution of `4s⁵ + (1 − 4s)⁵ = 0`, with
`0.373065827733272 ≤ s₄ < 0.373065827733273` (Eq. (47)), and `s₆` is the only real solution of
`4s⁷ + (1 − 4s)⁷ = 0`, with `0.359584649349992 ≤ s₆ < 0.359584649349993` (Eq. (49));
(c) `S₆` is a sixth-order and `S₈` an eighth-order approximant:
`S₆(x) = e^{x(A+B)} + O(x⁷)` and `S₈(x) = e^{x(A+B)} + O(x⁹)`. -/
theorem eq_46_49 {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (A B : 𝔸) :
    (∀ x : ℝ, S6 A B x =
      ((S2 A B (s4 * s2 * x)) ^ 2 * S2 A B (s4 * (1 - 4 * s2) * x) * (S2 A B (s4 * s2 * x)) ^ 2) ^ 2 *
        ((S2 A B ((1 - 4 * s4) * s2 * x)) ^ 2 * S2 A B ((1 - 4 * s4) * (1 - 4 * s2) * x) *
          (S2 A B ((1 - 4 * s4) * s2 * x)) ^ 2) *
        ((S2 A B (s4 * s2 * x)) ^ 2 * S2 A B (s4 * (1 - 4 * s2) * x) *
          (S2 A B (s4 * s2 * x)) ^ 2) ^ 2) ∧
    (4 * s4 ^ 5 + (1 - 4 * s4) ^ 5 = 0 ∧ ∀ s : ℝ, 4 * s ^ 5 + (1 - 4 * s) ^ 5 = 0 → s = s4) ∧
    ((0.373065827733272 : ℝ) ≤ s4 ∧ s4 < 0.373065827733273) ∧
    (4 * s6 ^ 7 + (1 - 4 * s6) ^ 7 = 0 ∧ ∀ s : ℝ, 4 * s ^ 7 + (1 - 4 * s) ^ 7 = 0 → s = s6) ∧
    ((0.359584649349992 : ℝ) ≤ s6 ∧ s6 < 0.359584649349993) ∧
    ((fun x : ℝ => S6 A B x - exp (x • (A + B))) =O[𝓝 0] fun x => x ^ 7) ∧
    ((fun x : ℝ => S8 A B x - exp (x • (A + B))) =O[𝓝 0] fun x => x ^ 9) := by sorry

end ExpProductFormula
