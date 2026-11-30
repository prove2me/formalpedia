-- Prove2me | Theorems.hex_08.hex_68.Thm_NRR_TopBottomSeparator_signedDistance_neg_of_mem_lower
-- name    : NRR.TopBottomSeparator.signedDistance_neg_of_mem_lower
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:00:18.200496+00:00
-- url     : https://prove2.me/theorems/0868289a-1699-5543-88c0-89e16887a571
-- title:
--   Top Bottom Separator: signed Distance neg of mem lower
-- statement:
--   The signed distance is strictly negative on the lower region.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/SignedDistance.lean#L75-L86
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/SignedDistance.lean#L75-L86

import Definitions.hex_43.hex_a3.Def_NRR_Multivalued_Separator_Fibers
import Definitions.hex_4f.hex_65.Def_NRR_Multivalued_Separator_Distance
import Definitions.hex_3d.hex_e6.Def_NRR_Multivalued_Separator_SignedDistance
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false
open NRR
open NRR.TopBottomSeparator
variable {X : Type*} [MetricSpace X] [Nonempty X]

theorem NRR.TopBottomSeparator.signedDistance_neg_of_mem_lower
    (S : TopBottomSeparator X)
    {z : X × SignedInterval}
    (hz : z ∈ S.lower) :
    S.signedDistance z < 0 := by sorry
