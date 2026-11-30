-- Prove2me | Theorems.hex_17.hex_67.Thm_NRR_FoxNeuwirthOrderComplex_Realization_support_vertex
-- name    : NRR.FoxNeuwirthOrderComplex.Realization.support_vertex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:24:53.313779+00:00
-- url     : https://prove2.me/theorems/17679420-a2d9-5a92-a786-263b9ece4ca7
-- title:
--   Realization: support vertex
-- statement:
--   The support of a vertex is the singleton containing that cell.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrderComplex.lean#L262-L268
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrderComplex.lean#L262-L268

import Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
import Definitions.hex_5d.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplex
set_option autoImplicit true
open NRR
variable {p d m l : Nat}
open NRR.FoxNeuwirthOrderComplex
noncomputable section
open NRR.FoxNeuwirthOrderComplex.Realization

theorem NRR.FoxNeuwirthOrderComplex.Realization.support_vertex (c : BarredPermutation p) :
    (vertex c).support = {c} := by sorry
