-- Prove2me | Theorems.hex_47.hex_01.Thm_NRR_FoxNeuwirthOrderComplex_FaceMap_id_apply
-- name    : NRR.FoxNeuwirthOrderComplex.FaceMap.id_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:23:27.016847+00:00
-- url     : https://prove2.me/theorems/470157e3-2b81-51e9-9299-a31ba9bd9d07
-- title:
--   Face Map: id apply
-- statement:
--   The Face Map construction uses the id apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrderComplex.lean#L296-L298
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrderComplex.lean#L296-L298

import Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
import Definitions.hex_5d.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplex
set_option autoImplicit true
open NRR
variable {p d m l : Nat}
open NRR.FoxNeuwirthOrderComplex
noncomputable section
open NRR.FoxNeuwirthOrderComplex.FaceMap

theorem NRR.FoxNeuwirthOrderComplex.FaceMap.id_apply (i : Fin (d + 1)) :
    id d i = i := by sorry

attribute [defeq] NRR.FoxNeuwirthOrderComplex.FaceMap.id_apply
