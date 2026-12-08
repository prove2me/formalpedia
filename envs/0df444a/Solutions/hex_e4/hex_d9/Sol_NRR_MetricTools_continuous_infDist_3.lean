-- Prove2me | solution 3 for NRR.MetricTools.continuous_infDist
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:26:55.727842+00:00
-- url     : https://prove2.me/submissions/dd8e5e08-41ab-45bb-8676-748caceb4986

import Mathlib
import Definitions.hex_4f.hex_65.Def_NRR_Multivalued_Separator_Distance
set_option autoImplicit true
open NRR NRR.MetricTools
variable {Z : Type*} [MetricSpace Z]
theorem solution
    (S : Set Z) :
    Continuous fun z : Z => Metric.infDist z S := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold Metric.infDist; first | fun_prop | continuity | measurability | simp_all | aesop)
