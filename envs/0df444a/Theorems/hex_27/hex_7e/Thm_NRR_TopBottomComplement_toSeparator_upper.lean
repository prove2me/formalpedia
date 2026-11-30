-- Prove2me | Theorems.hex_27.hex_7e.Thm_NRR_TopBottomComplement_toSeparator_upper
-- name    : NRR.TopBottomComplement.toSeparator_upper
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:51:39.229503+00:00
-- url     : https://prove2.me/theorems/277ecb01-d8c4-594f-9bc3-0f36a2f4d566
-- title:
--   Top Bottom Complement: to Separator upper
-- statement:
--   The Top Bottom Complement construction uses the to Separator upper property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/Complement.lean#L71-L75
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/Complement.lean#L71-L75

import Definitions.hex_2a.hex_37.Def_NRR_Multivalued_Separator_Basic
import Definitions.hex_c5.hex_8b.Def_NRR_Multivalued_Separator_Complement
set_option autoImplicit true
open NRR
open NRR.TopBottomComplement
variable {X : Type*} [TopologicalSpace X]
variable {carrier : Set (X × SignedInterval)}

theorem NRR.TopBottomComplement.toSeparator_upper
    (D : TopBottomComplement X carrier)
    (hcarrier : IsClosed carrier) :
    (D.toSeparator hcarrier).upper = D.upper := by sorry

attribute [defeq] NRR.TopBottomComplement.toSeparator_upper
