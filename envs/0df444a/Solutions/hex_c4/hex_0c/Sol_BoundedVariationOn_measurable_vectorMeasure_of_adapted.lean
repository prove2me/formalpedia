-- Prove2me | solution 1 for BoundedVariationOn.measurable_vectorMeasure_of_adapted
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T21:20:21.467849+00:00
-- url     : https://prove2.me/submissions/90aa9158-9de0-49d1-8152-efd06a526ac0

import Definitions.hex_b6.hex_98.Def_BrownianMotion_StochasticIntegral_MonotoneProcess_F003
import Theorems.hex_a3.hex_7c.Thm_BoundedVariationOn_measurable_vectorMeasure_of_measurable
open MeasureTheory Filter Function Set Topology ProbabilityTheory
open scoped ENNReal
variable {ι Ω E : Type*} [TopologicalSpace ι] [LinearOrder ι] {a b : ι}
variable {mΩ : MeasurableSpace Ω} {ℱ : Filtration ι mΩ}
variable {X : ι → Ω → ℝ} {Y : ι → Ω → E}
open BoundedVariationOn
variable [OrderTopology ι] [DenselyOrdered ι] [MeasurableSpace ι] [BorelSpace ι]
   [CompactIccSpace ι] [SecondCountableTopology ι]
variable [NormedAddCommGroup E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
theorem solution [SecondCountableTopology E]
    (ha : Adapted ℱ Y) (hvar : ∀ ω, BoundedVariationOn (Y · ω) univ) :
    Measurable fun ω => (hvar ω).vectorMeasure :=
  measurable_vectorMeasure_of_measurable (fun _ ↦ ha.measurable) hvar
