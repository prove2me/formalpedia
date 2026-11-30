-- Prove2me | Theorems.hex_16.hex_63.Thm_NRR_FoxNeuwirth_unsignedIncidence_of_facet
-- name    : NRR.FoxNeuwirth.unsignedIncidence_of_facet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:10:29.130404+00:00
-- url     : https://prove2.me/theorems/1663fa75-730c-57ad-83d8-c7c7862cbbb0
-- title:
--   Fox Neuwirth: unsigned Incidence of facet
-- statement:
--   The Fox Neuwirth construction uses the unsigned Incidence of facet property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrientedBoundary.lean#L47-L50
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrientedBoundary.lean#L47-L50

import Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
import Definitions.hex_95.hex_b1.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrientedBoundary
set_option autoImplicit true
open NRR
variable {p : Nat}
open NRR.FoxNeuwirth
noncomputable section

theorem NRR.FoxNeuwirth.unsignedIncidence_of_facet
    {a b : BarredPermutation p} (h : a.IsFacet b) :
    unsignedIncidence a b = 1 := by sorry
