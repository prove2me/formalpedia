-- Prove2me | solution 1 for stronglyMeasurable_vectorMeasure_Ioc
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:58:50.434001+00:00
-- url     : https://prove2.me/submissions/a9b8434b-06ce-48c6-ab0b-62dabe2eb5c5

import Definitions.hex_8d.hex_6a.Def_BrownianMotion_Auxiliary_Filtration_F000_BM8fd8dc52
import Definitions.hex_d8.hex_4c.Def_BrownianMotion_StochasticIntegral_Cadlag_F000_BM8fd8dc52
import Definitions.hex_c4.hex_cf.Def_BrownianMotion_StochasticIntegral_Cadlag_F001_BM8fd8dc52
import Definitions.hex_32.hex_7c.Def_BrownianMotion_StochasticIntegral_Cadlag_F002
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.VectorMeasure.BoundedVariation
import Mathlib.MeasureTheory.VectorMeasure.Variation.Defs
import Mathlib.Probability.Kernel.Defs
import Theorems.hex_4a.hex_a8.Thm_stronglyMeasurable_rightLim
open MeasureTheory Filter Function Set Topology ProbabilityTheory
open scoped ENNReal
variable {ι Ω E : Type*} [TopologicalSpace ι] [LinearOrder ι] {a b : ι}
variable {mΩ : MeasurableSpace Ω} {ℱ : Filtration ι mΩ}
variable {X : ι → Ω → ℝ} {Y : ι → Ω → E}
variable [OrderTopology ι] [SecondCountableTopology ι]
variable [NormedAddCommGroup E] [CompleteSpace E]
variable [DenselyOrdered ι]
variable [MeasurableSpace ι] [BorelSpace ι] [CompactIccSpace ι]
theorem solution
    (hY : ∀ i, StronglyMeasurable (Y i)) (hvar : ∀ ω, BoundedVariationOn (Y · ω) univ)
    {a b : ι} (hab : a ≤ b) :
    StronglyMeasurable fun ω => (hvar ω).vectorMeasure (Ioc a b) := by
  simpa [fun ω => (hvar ω).vectorMeasure_Ioc hab] using
    (continuous_sub.comp_stronglyMeasurable
      ((stronglyMeasurable_rightLim hY hvar b).prodMk (stronglyMeasurable_rightLim hY hvar a)))
