-- Prove2me | solution 1 for ContractMechDesigner.theorem_4_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:48:33.31142+00:00
-- url     : https://prove2.me/submissions/aa0c6cb1-5a36-48c6-823d-c948788ea8d3
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_ae.hex_4b.Thm_ContractMechDesigner_theorem_4_2_lower
import Theorems.hex_fa.hex_c3.Thm_ContractMechDesigner_theorem_4_2_poa
import Theorems.hex_90.hex_d6.Thm_ContractMechDesigner_theorem_4_2_podm_one
import Theorems.hex_91.hex_25.Thm_ContractMechDesigner_theorem_4_2_podm

open MeasureTheory ProbabilityTheory Set ContractMechDesigner

theorem solution :
    (∀ {n m : ℕ} (I : Instance n m) (r : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ],
      0 < n → Assumption23 μ → IsMHR μ → (∀ i, reward I i = r) → (∀ i, contribLaw I i = μ) →
      secondBest μ n ≤ 3.033 * optimalPayoff I ∧ firstBest μ n ≤ Real.exp 2 * optimalPayoff I ∧
        (n = 1 → secondBest μ n ≤ Real.exp 1 * optimalPayoff I)) ∧
    (∀ ε : ℝ, 0 < ε →
      ∃ (n m : ℕ) (I : Instance n m) (r : ℝ) (μ : Measure ℝ) (_ : IsProbabilityMeasure μ),
        0 < n ∧ Assumption23 μ ∧ IsMHR μ ∧ (∀ i, reward I i = r) ∧ (∀ i, contribLaw I i = μ) ∧
        (Real.exp 1 - ε) * optimalPayoff I ≤ secondBest μ n) ∧
    (∀ ε : ℝ, 0 < ε →
      ∃ (n m : ℕ) (I : Instance n m) (r : ℝ) (μ : Measure ℝ) (_ : IsProbabilityMeasure μ),
        0 < n ∧ Assumption23 μ ∧ IsMHR μ ∧ (∀ i, reward I i = r) ∧ (∀ i, contribLaw I i = μ) ∧
        (Real.exp 2 - ε) * optimalPayoff I ≤ firstBest μ n) ∧
    (∀ ε : ℝ, 0 < ε →
      ∃ (n m : ℕ) (I : Instance n m) (r : ℝ) (μ : Measure ℝ) (_ : IsProbabilityMeasure μ),
        n = 1 ∧ Assumption23 μ ∧ IsMHR μ ∧ (∀ i, reward I i = r) ∧ (∀ i, contribLaw I i = μ) ∧
        (Real.exp 1 - ε) * optimalPayoff I ≤ secondBest μ n) := by
  obtain ⟨h1, h2, h3⟩ := theorem_4_2_lower
  refine ⟨fun I r μ _ hn hμ hm hr hF => ⟨theorem_4_2_podm I r μ hn hμ hm hr hF,
    theorem_4_2_poa I r μ hn hμ hm hr hF, theorem_4_2_podm_one I r μ hn hμ hm hr hF⟩, h1, h2, h3⟩
