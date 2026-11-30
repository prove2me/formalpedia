-- Prove2me | Theorems.hex_33.hex_70.Thm_NRR_NiceMV_isClosed_zeroSet
-- name    : NRR.NiceMV.isClosed_zeroSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:53:17.475489+00:00
-- url     : https://prove2.me/theorems/33708345-c84d-5c66-a6cb-06fc26456f39
-- title:
--   Nice MV: is Closed zero Set
-- statement:
--   The Nice MV construction uses the is Closed zero Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/ZeroSet.lean#L44-L47
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/ZeroSet.lean#L44-L47

import Definitions.hex_9b.hex_0c.Def_NRR_Multivalued_Nice
import Definitions.hex_23.hex_1f.Def_NRR_Multivalued_ZeroSet
set_option autoImplicit true
open NRR
variable {X : Type*} [TopologicalSpace X]
open NRR.NiceMV

theorem NRR.NiceMV.isClosed_zeroSet
    (φ : NiceMV X) :
    IsClosed φ.zeroSet := by sorry
