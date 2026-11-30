-- Prove2me | solution 1 for ProbabilityTheory.maximal_ineq_norm
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T00:09:44.787208+00:00
-- url     : https://prove2.me/submissions/88ca9132-cd32-4784-9b5c-c4d2272bd60d

import Definitions.hex_d8.hex_4c.Def_BrownianMotion_StochasticIntegral_Cadlag_F000_BM8fd8dc52
import Definitions.hex_c4.hex_cf.Def_BrownianMotion_StochasticIntegral_Cadlag_F001_BM8fd8dc52
import Definitions.hex_32.hex_7c.Def_BrownianMotion_StochasticIntegral_Cadlag_F002
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Probability.Process.Adapted
import Theorems.hex_2b.hex_ce.Thm_MeasureTheory_Martingale_submartingale_norm
import Theorems.hex_c9.hex_4a.Thm_ProbabilityTheory_maximal_ineq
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
theorem solution (hmar : Martingale X 𝓕 P) (ε : ℝ) (n : ι)
    (hX_cont : ∀ ω, IsRightContinuous (X · ω)) :
    ε • P.real {ω | ε ≤ ⨆ i : Set.Iic n, ‖X i ω‖} ≤
      ∫ ω in {ω | ε ≤ ⨆ i : Set.Iic n, ‖X i ω‖}, ‖X n ω‖ ∂P := by
  refine maximal_ineq hmar.submartingale_norm (fun _ _ ↦ norm_nonneg _) ε n fun ω => ?_
  exact (hX_cont ω).continuous_comp continuous_norm
