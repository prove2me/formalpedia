-- Prove2me | solution 1 for MeasureTheory.StronglyAdapted.stronglyMeasurable_path
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:45:43.853276+00:00
-- url     : https://prove2.me/submissions/b377d650-c244-4551-9bd7-72611ea61eeb

import Definitions.hex_d8.hex_4c.Def_BrownianMotion_StochasticIntegral_Cadlag_F000_BM8fd8dc52
import Definitions.hex_c4.hex_cf.Def_BrownianMotion_StochasticIntegral_Cadlag_F001_BM8fd8dc52
import Definitions.hex_32.hex_7c.Def_BrownianMotion_StochasticIntegral_Cadlag_F002
import Mathlib.Probability.Process.Adapted
import Theorems.hex_7d.hex_b1.Thm_MeasureTheory_stronglyMeasurable_path_of_isRightContinuous
open Filter Function Set TopologicalSpace
open scoped Topology
open MeasureTheory
variable {ι Ω E : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] {X : ι → Ω → E}
theorem solution {𝓕 : Filtration ι mΩ}
    (hX : StronglyAdapted 𝓕 X) (hX_cont : ∀ ω, IsRightContinuous (X · ω)) :
    StronglyMeasurable (fun ω ↦ (X · ω)) :=
  stronglyMeasurable_path_of_isRightContinuous (fun i ↦ (hX i).mono (𝓕.le i)) hX_cont
