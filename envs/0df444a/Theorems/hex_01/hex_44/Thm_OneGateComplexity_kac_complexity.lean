-- Prove2me | Theorems.hex_01.hex_44.Thm_OneGateComplexity_kac_complexity
-- name    : OneGateComplexity.kac_complexity
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:36:21.629535+00:00
-- url     : https://prove2.me/theorems/01448be7-3af9-584d-8592-13d52021af85
-- title:
--   Kac complexity bound (Section 6, unnumbered display) — $\mathbb P[C_{1/4}(U_T)\le cT/(\log n+\log T)]\le e^{-\Omega(T)}$
-- statement:
--   For Kac's random walk on $SO(N)$, $N=2^n$, with $C_\epsilon$ the minimum number of 2-local orthogonal gates ($O(4)$ on any pair of qubits) approximating within operator-norm error $\epsilon$: there exist absolute constants $c_0,c,a>0$ such that for all $n$ and all $2\le T\le c_0N$,
--   $$\mathbb P\Big[C_{1/4}(U_T)\le\frac{cT}{\log n+\log T}\Big]\le\exp(-aT).$$
--
--   Differences from the source:
--   - reading: 2-local orthogonal gates → elements of O(4) acting on any pair of qubits (tensored with the identity); reason: the larger gate set gives a smaller complexity, so the O(4) statement implies the SO(4) one
--   - reading: the display states no range of T; it follows from Theorem 4 → 2 ≤ T ≤ c₀N with its own ∃ c₀; reason: the display is derived from Theorem 4, whose range is 2 ≤ T ≤ c₀N
--   - reading: exp(−Ω(T)) (Ω an unspecified absolute constant) → explicit constant a > 0 quantified before n, T (and V); reason: 'absolute constant' and Ω(·) mean constants independent of n, T and V (p. 3); no prefactor
--   - encoding: a uniformly random pair of coordinates i, j and θ uniform on [0, 2π) → an ordered pair of distinct coordinates, uniform, and θ uniform on ℝ/2πℤ; reason: reversing the pair turns θ into −θ, which preserves the uniform law; the uniform law on ℝ/2πℤ is that of [0, 2π); same law of U_T
--   - encoding: C_{1/4}(U_T) ≤ x → (complexityO (1/4) U : ℝ≥0∞) ≤ ENNReal.ofReal x, complexityO ∈ ℕ∞ (⊤ if no circuit approximates); reason: the least number of gates is attained; same event for x ≥ 0
--   - encoding: P[event] → Measure.real of the event under the product law of the path; reason: Lean convention; the paper's probability space is the product of the one-step laws
--   - encoding: n ≥ 1 implicit (N = 2^n ≥ 2, so a pair of distinct coordinates exists) → every n : ℕ; reason: for n = 0 (N = 1) there is no pair of distinct coordinates, the step law is the zero measure and the claim holds trivially for T ≥ 1; no instance of the source is changed
-- source:
--   Zhi Li, One Gate at a Time: Complexity Growth in Random Quantum Circuits, arXiv:2609.17457v1, Kac complexity bound (Section 6, unnumbered display, PDF 21), p. 21

import Mathlib
import Definitions.hex_3e.hex_6a.Def_OneGateComplexity_Kac

open Matrix MeasureTheory
open scoped ENNReal

namespace OneGateComplexity

/-- Kac complexity bound (arXiv:2609.17457v1, Section 6, unnumbered display, p. 21). For Kac's
walk on `SO(N)`, `N = 2^n`, with `C_ε` counting 2-local orthogonal gates: there exist absolute
constants `c₀, c, a > 0` such that for all `n` and `2 ≤ T ≤ c₀N`,
`P[C_{1/4}(U_T) ≤ cT/(log n + log T)] ≤ exp(−aT)`. -/
theorem kac_complexity :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ a : ℝ, 0 < a ∧ ∀ n T : ℕ, 2 ≤ T →
      (T : ℝ) ≤ c₀ * 2 ^ n →
        (kacLaw n T).real
            {ω | (complexityO (1 / 4) (kacU ω) : ℝ≥0∞) ≤
              ENNReal.ofReal (c * T / (Real.log n + Real.log T))} ≤
          Real.exp (-(a * T)) := by sorry

end OneGateComplexity
