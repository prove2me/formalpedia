-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.unit_exponential_calendar_product_measure
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:06:56.143061+00:00
-- url     : https://prove2.me/submissions/0721c3fd-ea28-4f5b-b0b7-a172295190a1

import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Measure.Prod
import Theorems.hex_1c.hex_0a.Thm_Kyprianou_Ch08_StageB_unit_exponential_division_calendar_law

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open Kyprianou.Ch08.StageB

/-- Transport any joint observation of the path base point and the
positive-rate calendar observation from the common Exp(1) product. -/
theorem solution {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (p : ℝ) (hp : 0 < p) :
    MeasurePreserving (fun z : Ω × ℝ => (z.1, z.2 / p))
      (P.prod (expMeasure 1)) (P.prod (expMeasure p)) := by
  haveI hE : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  have hm : Measurable (fun x : ℝ => x / p) := by fun_prop
  refine ⟨measurable_fst.prodMk (hm.comp measurable_snd), ?_⟩
  change Measure.map (Prod.map id (fun x : ℝ => x / p)) (P.prod (expMeasure 1)) = _
  have hh := (Measure.map_prod_map P (expMeasure 1) measurable_id hm).symm
  simpa only [Measure.map_id, unit_exponential_division_calendar_law p hp] using hh
