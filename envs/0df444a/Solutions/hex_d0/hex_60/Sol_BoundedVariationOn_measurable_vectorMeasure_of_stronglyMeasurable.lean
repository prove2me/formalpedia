-- Prove2me | solution 1 for BoundedVariationOn.measurable_vectorMeasure_of_stronglyMeasurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T21:06:08.828809+00:00
-- url     : https://prove2.me/submissions/437dcd0d-395b-4e68-82f8-2b35d15873e3

import Definitions.hex_b6.hex_98.Def_BrownianMotion_StochasticIntegral_MonotoneProcess_F003
import Theorems.hex_53.hex_1d.Thm_MeasureTheory_VectorMeasure_measurable_of_measurable_coe
import Theorems.hex_da.hex_48.Thm_stronglyMeasurable_vectorMeasure_Ioc
import Theorems.hex_e5.hex_09.Thm_stronglyMeasurable_vectorMeasure_univ
open MeasureTheory Filter Function Set Topology ProbabilityTheory
open scoped ENNReal
variable {ι Ω E : Type*} [TopologicalSpace ι] [LinearOrder ι] {a b : ι}
variable {mΩ : MeasurableSpace Ω} {ℱ : Filtration ι mΩ}
variable {X : ι → Ω → ℝ} {Y : ι → Ω → E}
open BoundedVariationOn
variable [OrderTopology ι] [DenselyOrdered ι] [MeasurableSpace ι] [BorelSpace ι]
   [CompactIccSpace ι] [SecondCountableTopology ι]
variable [NormedAddCommGroup E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
theorem solution
    (hY : ∀ i, StronglyMeasurable (Y i)) (hvar : ∀ ω, BoundedVariationOn (Y · ω) univ) :
    Measurable fun ω => (hvar ω).vectorMeasure := by
  refine VectorMeasure.measurable_of_measurable_coe fun s hs ↦ StronglyMeasurable.measurable ?_
  induction s, hs using MeasurableSpace.induction_on_inter
      (‹BorelSpace ι›.measurable_eq.trans (borel_eq_generateFrom_Ioc ι))
      (isPiSystem_Ioc id id) with
  | empty => simpa using stronglyMeasurable_const
  | basic s hs =>
      obtain ⟨a, b, hlt, rfl⟩ := hs
      simpa using stronglyMeasurable_vectorMeasure_Ioc hY hvar hlt.le
  | compl s hs ihs =>
      simpa [fun ω => (hvar ω).vectorMeasure.of_compl hs] using
        continuous_sub.comp_stronglyMeasurable
          ((stronglyMeasurable_vectorMeasure_univ hY hvar).prodMk ihs)
  | iUnion f hfd hfm ihf =>
      refine stronglyMeasurable_of_tendsto atTop
        (fun n => (Finset.range n).stronglyMeasurable_sum fun i hi => ihf i) ?_
      simp only [tendsto_pi_nhds, Finset.sum_apply]
      exact fun ω ↦ ((hvar ω).vectorMeasure.m_iUnion' hfm hfd).tendsto_sum_nat
