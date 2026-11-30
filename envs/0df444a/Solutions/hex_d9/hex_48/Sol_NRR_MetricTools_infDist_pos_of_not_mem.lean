-- Prove2me | solution 1 for NRR.MetricTools.infDist_pos_of_not_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:12:41.646564+00:00
-- url     : https://prove2.me/submissions/457e2bba-c081-4004-8418-303db3571d56

import Mathlib
import Definitions.hex_4f.hex_65.Def_NRR_Multivalued_Separator_Distance

set_option autoImplicit true
open NRR NRR.MetricTools
variable {Z : Type*} [MetricSpace Z]
namespace NRR.MetricTools
theorem _root_.solution
    {S : Set Z} (hSclosed : IsClosed S) (hSne : S.Nonempty)
    {z : Z} (hz : z ∉ S) :
    0 < Metric.infDist z S :=
  (hSclosed.notMem_iff_infDist_pos hSne).1 hz
end NRR.MetricTools
