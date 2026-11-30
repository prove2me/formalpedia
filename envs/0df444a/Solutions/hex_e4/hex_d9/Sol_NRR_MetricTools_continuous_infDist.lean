-- Prove2me | solution 1 for NRR.MetricTools.continuous_infDist
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:12:29.616186+00:00
-- url     : https://prove2.me/submissions/9d9f71f0-e337-4eb8-829e-8467dd1f366a

import Mathlib
import Definitions.hex_4f.hex_65.Def_NRR_Multivalued_Separator_Distance

set_option autoImplicit true
open NRR NRR.MetricTools
variable {Z : Type*} [MetricSpace Z]
namespace NRR.MetricTools
theorem _root_.solution
    (S : Set Z) :
    Continuous fun z : Z => Metric.infDist z S :=
  Metric.continuous_infDist_pt S
end NRR.MetricTools
