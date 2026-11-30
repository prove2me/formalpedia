-- Prove2me | Theorems.hex_11.hex_5c.Thm_NRR_TopBottomSeparator_bottom_mem_lower
-- name    : NRR.TopBottomSeparator.bottom_mem_lower
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:52:15.419484+00:00
-- url     : https://prove2.me/theorems/115ca74e-0563-5194-83ee-b2775b70dedd
-- title:
--   Top Bottom Separator: bottom mem lower
-- statement:
--   The bottom boundary point at `x` lies in the lower region.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/Basic.lean#L116-L119
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/Basic.lean#L116-L119

import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval
import Definitions.hex_2a.hex_37.Def_NRR_Multivalued_Separator_Basic
set_option autoImplicit true
open NRR
open NRR.TopBottomSeparator
variable {X : Type*} [TopologicalSpace X]

theorem NRR.TopBottomSeparator.bottom_mem_lower
    (S : TopBottomSeparator X) (x : X) :
    (x, SignedInterval.left) ∈ S.lower := by sorry
