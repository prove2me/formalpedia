-- Prove2me | Theorems.hex_17.hex_38.Thm_NRR_FoxNeuwirth_boundarySupport_eq_facets
-- name    : NRR.FoxNeuwirth.boundarySupport_eq_facets
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:21:39.651784+00:00
-- url     : https://prove2.me/theorems/1738591a-a3b0-5ccf-a45f-0aa40a1545d4
-- title:
--   Fox Neuwirth: boundary Support eq facets
-- statement:
--   Boundary support agrees exactly with the combinatorial facet set.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrientedBoundary.lean#L120-L123
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrientedBoundary.lean#L120-L123

import Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
import Definitions.hex_95.hex_b1.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrientedBoundary
set_option autoImplicit true
open NRR
variable {p : Nat}
open NRR.FoxNeuwirth
noncomputable section

theorem NRR.FoxNeuwirth.boundarySupport_eq_facets (b : BarredPermutation p) :
    boundarySupport b = facets b := by sorry
