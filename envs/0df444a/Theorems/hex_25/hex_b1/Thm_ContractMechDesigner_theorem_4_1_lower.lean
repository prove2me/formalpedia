-- Prove2me | Theorems.hex_25.hex_b1.Thm_ContractMechDesigner_theorem_4_1_lower
-- name    : ContractMechDesigner.theorem_4_1_lower
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T19:06:08.606499+00:00
-- url     : https://prove2.me/theorems/25b1ca10-a74c-5c2a-8a8e-ece3eab24e75
-- title:
--   Theorem 4.1 lower bounds: PoDM $=\Omega(\log\kappa)$, PoA $=\Omega((\log\kappa)^2)$ (Example C.2)
-- statement:
--   **Tightness of Theorem 4.1.** There are absolute constants $c>0$ and $\kappa_0\ge1$ such that for every $\kappa\ge\kappa_0$ there is an instance with identical expected rewards $r$ and i.i.d. contributions whose law $F$ satisfies Assumption 2.3, with support $[\underline w,\bar w]$, $0<\underline w\le\bar w\le r$ and $\bar w\le\kappa\underline w$, for which simultaneously
--
--   $$
--   U_{sb}\;\ge\;c\,\log\kappa\cdot U^*\qquad\text{and}\qquad U_{fb}\;\ge\;c\,(\log\kappa)^2\cdot U^* .
--   $$
--
--   This is the lower-bound half of Theorem 4.1: the orders $\log\kappa$ (PoDM) and $(\log\kappa)^2$ (PoA) cannot be improved. The paper obtains it from Example C.2, a single agent whose virtual value is piecewise constant and doubles from piece to piece (pp. 36 and 41).
-- source:
--   Bai, Feng, Liu, Ma and Xiao, Contracting with a Mechanism Designer, arXiv:2507.12054v2, Theorem 4.1, p. 18 (PDF 19); proof in §C.3, pp. 36–41 (PDF 37–42), Example C.2 p. 36

import Mathlib
import Definitions.hex_47.hex_5f.Def_ContractMechDesigner_SingleItem
import Definitions.hex_0e.hex_01.Def_ContractMechDesigner_Model
import Definitions.hex_c1.hex_81.Def_ContractMechDesigner_OptimalMechanism
import Definitions.hex_36.hex_a1.Def_ContractMechDesigner_Benchmarks

open MeasureTheory ProbabilityTheory Set

namespace ContractMechDesigner
theorem theorem_4_1_lower :
    ∃ c : ℝ, 0 < c ∧ ∃ κ₀ : ℝ, 1 ≤ κ₀ ∧ ∀ κ : ℝ, κ₀ ≤ κ →
      ∃ (n m : ℕ) (I : Instance n m) (r w wbar : ℝ) (μ : Measure ℝ) (_ : IsProbabilityMeasure μ),
        0 < n ∧ Assumption23 μ ∧ (∀ i, reward I i = r) ∧ (∀ i, contribLaw I i = μ) ∧
        μ.support = Icc w wbar ∧ 0 < w ∧ w ≤ wbar ∧ wbar ≤ r ∧ wbar ≤ κ * w ∧
        c * Real.log κ * optimalPayoff I ≤ secondBest μ n ∧
        c * Real.log κ ^ 2 * optimalPayoff I ≤ firstBest μ n := by sorry
end ContractMechDesigner
