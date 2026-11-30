-- Prove2me | Theorems.hex_05.hex_ec.Thm_NRR_FoxNeuwirthOrderComplex_FaceMap_comp_apply
-- name    : NRR.FoxNeuwirthOrderComplex.FaceMap.comp_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:23:25.542167+00:00
-- url     : https://prove2.me/theorems/05ec3d28-5dc2-5ac3-be49-47b9594eb3d4
-- title:
--   Face Map: comp apply
-- statement:
--   The Face Map construction uses the comp apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrderComplex.lean#L300-L303
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrderComplex.lean#L300-L303

import Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
import Definitions.hex_5d.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplex
set_option autoImplicit true
open NRR
variable {p d m l : Nat}
open NRR.FoxNeuwirthOrderComplex
noncomputable section
open NRR.FoxNeuwirthOrderComplex.FaceMap

theorem NRR.FoxNeuwirthOrderComplex.FaceMap.comp_apply
    (f : FaceMap m d) (g : FaceMap l m) (i : Fin (l + 1)) :
    f.comp g i = f (g i) := by sorry

attribute [defeq] NRR.FoxNeuwirthOrderComplex.FaceMap.comp_apply
