-- Prove2me | Theorems.hex_10.hex_aa.Thm_NRR_FoxNeuwirthOrderComplex_Simplex_restrict_apply
-- name    : NRR.FoxNeuwirthOrderComplex.Simplex.restrict_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:23:28.287167+00:00
-- url     : https://prove2.me/theorems/10aa4aa3-67cf-5395-88bf-b966468f7901
-- title:
--   Simplex: restrict apply
-- statement:
--   The Simplex construction uses the restrict apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrderComplex.lean#L315-L318
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrderComplex.lean#L315-L318

import Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
import Definitions.hex_5d.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplex
set_option autoImplicit true
open NRR
variable {p d m l : Nat}
open NRR.FoxNeuwirthOrderComplex
noncomputable section
open NRR.FoxNeuwirthOrderComplex.Simplex

theorem NRR.FoxNeuwirthOrderComplex.Simplex.restrict_apply
    (s : Simplex p d) (f : FaceMap m d) (i : Fin (m + 1)) :
    s.restrict f i = s (f i) := by sorry

attribute [defeq] NRR.FoxNeuwirthOrderComplex.Simplex.restrict_apply
