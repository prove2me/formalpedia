-- Prove2me | Theorems.hex_39.hex_ad.Thm_NRR_NiceMV_continuous_eval_right
-- name    : NRR.NiceMV.continuous_eval_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:54:39.442597+00:00
-- url     : https://prove2.me/theorems/39adc8c2-01c0-5512-8417-a70895a2c68f
-- title:
--   Nice MV: continuous eval right
-- statement:
--   The Nice MV construction uses the continuous eval right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Nice.lean#L52-L55
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Nice.lean#L52-L55

import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval
import Definitions.hex_9b.hex_0c.Def_NRR_Multivalued_Nice
set_option autoImplicit true
open NRR
variable {X : Type*} [TopologicalSpace X]
open NRR.NiceMV

theorem NRR.NiceMV.continuous_eval_right
    (φ : NiceMV X) :
    Continuous fun x : X => φ.eval x SignedInterval.right := by sorry
