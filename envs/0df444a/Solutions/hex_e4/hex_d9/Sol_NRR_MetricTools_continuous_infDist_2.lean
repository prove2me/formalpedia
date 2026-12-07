-- Prove2me | solution 2 for NRR.MetricTools.continuous_infDist
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:49:00.765227+00:00
-- url     : https://prove2.me/submissions/a95f50e7-1a5d-4f40-ba6a-247148e4ae30

import Mathlib
import Definitions.hex_4f.hex_65.Def_NRR_Multivalued_Separator_Distance
set_option autoImplicit true
open NRR NRR.MetricTools
variable {Z : Type*} [MetricSpace Z]
theorem solution
    (S : Set Z) :
    Continuous fun z : Z => Metric.infDist z S := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
