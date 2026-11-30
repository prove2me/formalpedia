-- Prove2me | Theorems.hex_3e.hex_d9.Thm_NRR_NiceMV_eval_def
-- name    : NRR.NiceMV.eval_def
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:50:21.754924+00:00
-- url     : https://prove2.me/theorems/3ed93f0a-4ee6-535a-b16a-f31cd497da7f
-- title:
--   Nice MV: eval def
-- statement:
--   The Nice MV construction uses the eval def property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Nice.lean#L37-L39
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Nice.lean#L37-L39

import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval
import Definitions.hex_9b.hex_0c.Def_NRR_Multivalued_Nice
set_option autoImplicit true
open NRR
variable {X : Type*} [TopologicalSpace X]
open NRR.NiceMV

theorem NRR.NiceMV.eval_def
    (φ : NiceMV X) (x : X) (y : SignedInterval) :
    φ.eval x y = φ.evalMap (x, y) := by sorry

attribute [defeq] NRR.NiceMV.eval_def
