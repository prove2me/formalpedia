-- Prove2me | solution 3 for probabilityMeasure_map_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:27:50.432601+00:00
-- url     : https://prove2.me/submissions/13202640-d782-4062-a853-d7211e914bdc

import Mathlib
import Definitions.hex_b2.hex_e5.Def_BicausalOT_DescriptiveSetTheory_CouplingsCompact
set_option autoImplicit false
open MeasureTheory Topology
noncomputable section
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
theorem solution (γ : ProbabilityMeasure Ω) (μ : ProbabilityMeasure Ω')
    {f : Ω → Ω'} (hf : Measurable f) :
    γ.map hf.aemeasurable = μ ↔ (γ : Measure Ω).map f = (μ : Measure Ω') := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
