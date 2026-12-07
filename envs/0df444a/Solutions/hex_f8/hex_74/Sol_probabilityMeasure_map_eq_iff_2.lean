-- Prove2me | solution 2 for probabilityMeasure_map_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:43:57.308295+00:00
-- url     : https://prove2.me/submissions/d3194017-8834-47a3-b278-2aeb592743cc

import Mathlib
import Definitions.hex_b2.hex_e5.Def_BicausalOT_DescriptiveSetTheory_CouplingsCompact
set_option autoImplicit false
open MeasureTheory Topology
noncomputable section
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
theorem solution (γ : ProbabilityMeasure Ω) (μ : ProbabilityMeasure Ω')
    {f : Ω → Ω'} (hf : Measurable f) :
    γ.map hf.aemeasurable = μ ↔ (γ : Measure Ω).map f = (μ : Measure Ω') := by 
  first | fun_prop | measurability | exact measurable_const | exact measurable_id | exact aemeasurable_const
