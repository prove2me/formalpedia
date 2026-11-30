-- Prove2me | solution 1 for stronglyMeasurable_vectorMeasure_univ
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:50:58.143773+00:00
-- url     : https://prove2.me/submissions/4b0a641e-f495-4a73-a75c-0cb8ade42259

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
import Theorems.hex_25.hex_14.Thm_stronglyMeasurable_limUnder_atBot
import Theorems.hex_25.hex_37.Thm_stronglyMeasurable_limUnder_atTop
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
    (hY : ∀ i, StronglyMeasurable (Y i)) (hvar : ∀ ω, BoundedVariationOn (Y · ω) univ) :
    StronglyMeasurable fun ω => (hvar ω).vectorMeasure univ := by
  by_cases! hι : IsEmpty ι
  · simpa [eq_empty_of_isEmpty] using stronglyMeasurable_const
  · simpa [(hvar _).vectorMeasure_univ] using
      (continuous_sub.comp_stronglyMeasurable ((stronglyMeasurable_limUnder_atTop hY hvar).prodMk
        (stronglyMeasurable_limUnder_atBot hY hvar)))
