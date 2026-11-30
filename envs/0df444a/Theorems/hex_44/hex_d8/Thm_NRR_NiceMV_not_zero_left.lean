-- Prove2me | Theorems.hex_44.hex_d8.Thm_NRR_NiceMV_not_zero_left
-- name    : NRR.NiceMV.not_zero_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:53:27.419452+00:00
-- url     : https://prove2.me/theorems/44d8b2ad-5478-5cb0-be62-fb76a437cd82
-- title:
--   Nice MV: not zero left
-- statement:
--   The Nice MV construction uses the not zero left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/ZeroSet.lean#L81-L84
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/ZeroSet.lean#L81-L84

import Definitions.hex_9b.hex_0c.Def_NRR_Multivalued_Nice
import Definitions.hex_23.hex_1f.Def_NRR_Multivalued_ZeroSet
set_option autoImplicit true
open NRR
variable {X : Type*} [TopologicalSpace X]
open NRR.NiceMV

theorem NRR.NiceMV.not_zero_left
    (φ : NiceMV X) (x : X) :
    ¬ φ.Zero x SignedInterval.left := by sorry
