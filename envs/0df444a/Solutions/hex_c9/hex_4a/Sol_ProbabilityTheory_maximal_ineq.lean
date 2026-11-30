-- Prove2me | solution 1 for ProbabilityTheory.maximal_ineq
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T00:01:44.326602+00:00
-- url     : https://prove2.me/submissions/2b7b65b3-a5d2-483c-8956-7efe88117553

import Definitions.hex_d8.hex_4c.Def_BrownianMotion_StochasticIntegral_Cadlag_F000_BM8fd8dc52
import Definitions.hex_c4.hex_cf.Def_BrownianMotion_StochasticIntegral_Cadlag_F001_BM8fd8dc52
import Definitions.hex_32.hex_7c.Def_BrownianMotion_StochasticIntegral_Cadlag_F002
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Probability.Process.Adapted
import Theorems.hex_11.hex_9e.Thm_ProbabilityTheory_maximal_ineq_nonneg
open MeasureTheory Filter Finset Function TopologicalSpace
open scoped ENNReal NNReal Topology
open ProbabilityTheory
variable {ι Ω E : Type*} [LinearOrder ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ι → Ω → E} {𝓕 : Filtration ι mΩ}
  {Y : ι → Ω → ℝ} [IsFiniteMeasure P]
section Countable
variable [Countable ι]
end Countable
variable [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
theorem solution (hsub : Submartingale Y 𝓕 P) (hnonneg : 0 ≤ Y) (ε : ℝ) (n : ι)
    (hY_cont : ∀ ω, IsRightContinuous (Y · ω)) :
    ε * P.real {ω | ε ≤ ⨆ i : Set.Iic n, Y i ω} ≤
      ∫ ω in {ω | ε ≤ ⨆ i : Set.Iic n, Y i ω}, Y n ω ∂P := by
  by_cases! hε : 0 ≤ ε
  · exact maximal_ineq_nonneg hsub hnonneg ⟨ε, hε⟩ n hY_cont
  · exact (mul_nonpos_of_nonpos_of_nonneg hε.le measureReal_nonneg).trans
      (integral_nonneg (hnonneg n))
