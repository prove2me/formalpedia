-- Prove2me | Theorems.hex_2f.hex_a6.Thm_NRR_NiceMV_isClosed_zeroFiber
-- name    : NRR.NiceMV.isClosed_zeroFiber
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:53:26.533786+00:00
-- url     : https://prove2.me/theorems/2fa62594-80bd-509e-85b2-ae003ce136be
-- title:
--   Nice MV: is Closed zero Fiber
-- statement:
--   The Nice MV construction uses the is Closed zero Fiber property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/ZeroSet.lean#L49-L52
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/ZeroSet.lean#L49-L52

import Definitions.hex_9b.hex_0c.Def_NRR_Multivalued_Nice
import Definitions.hex_23.hex_1f.Def_NRR_Multivalued_ZeroSet
set_option autoImplicit true
open NRR
variable {X : Type*} [TopologicalSpace X]
open NRR.NiceMV

theorem NRR.NiceMV.isClosed_zeroFiber
    (φ : NiceMV X) (x : X) :
    IsClosed (φ.zeroFiber x) := by sorry
