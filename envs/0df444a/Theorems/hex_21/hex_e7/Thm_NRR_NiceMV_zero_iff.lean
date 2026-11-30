-- Prove2me | Theorems.hex_21.hex_e7.Thm_NRR_NiceMV_zero_iff
-- name    : NRR.NiceMV.zero_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:51:15.00773+00:00
-- url     : https://prove2.me/theorems/21e73b2b-f1a9-5a01-8ebc-fc0134f8735d
-- title:
--   Nice MV: zero iff
-- statement:
--   The Nice MV construction uses the zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/ZeroSet.lean#L35-L37
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/ZeroSet.lean#L35-L37

import Definitions.hex_9b.hex_0c.Def_NRR_Multivalued_Nice
import Definitions.hex_23.hex_1f.Def_NRR_Multivalued_ZeroSet
set_option autoImplicit true
open NRR
variable {X : Type*} [TopologicalSpace X]
open NRR.NiceMV

theorem NRR.NiceMV.zero_iff
    (φ : NiceMV X) (x : X) (y : SignedInterval) :
    φ.Zero x y ↔ φ.eval x y = 0 := by sorry
