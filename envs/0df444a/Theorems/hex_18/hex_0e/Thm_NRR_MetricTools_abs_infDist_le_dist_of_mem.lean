-- Prove2me | Theorems.hex_18.hex_0e.Thm_NRR_MetricTools_abs_infDist_le_dist_of_mem
-- name    : NRR.MetricTools.abs_infDist_le_dist_of_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:04:24.017543+00:00
-- url     : https://prove2.me/theorems/180e18f3-7c28-59a8-adef-7e225801be97
-- title:
--   Metric Tools: abs inf Dist le dist of mem
-- statement:
--   The absolute value of the distance is bounded by the distance to any point of the set.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/Distance.lean#L52-L56
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/Distance.lean#L52-L56

import Mathlib
import Definitions.hex_4f.hex_65.Def_NRR_Multivalued_Separator_Distance
set_option autoImplicit true
open NRR NRR.MetricTools
variable {Z : Type*} [MetricSpace Z]

theorem NRR.MetricTools.abs_infDist_le_dist_of_mem
    {S : Set Z} {z s : Z} (hs : s ∈ S) :
    |Metric.infDist z S| ≤ dist z s := by sorry
