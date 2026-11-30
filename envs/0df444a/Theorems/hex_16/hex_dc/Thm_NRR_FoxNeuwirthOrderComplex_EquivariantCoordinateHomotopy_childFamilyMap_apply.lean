-- Prove2me | Theorems.hex_16.hex_dc.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantCoordinateHomotopy_childFamilyMap_apply
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantCoordinateHomotopy.childFamilyMap_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:14:23.617118+00:00
-- url     : https://prove2.me/theorems/16dca3fb-8ae6-50d5-8702-3c17dd063b60
-- title:
--   Equivariant Coordinate Homotopy: child Family Map apply
-- statement:
--   The Equivariant Coordinate Homotopy construction uses the child Family Map apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ChildMapLocalHomotopy.lean#L36-L41
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ChildMapLocalHomotopy.lean#L36-L41

import Definitions.hex_4f.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantCoordinateHomotopy
import Definitions.hex_41.hex_30.Def_NRR_PrimePolyhedron_FoxNeuwirth_NegativeReferenceCoordinateMap
import Mathlib.Topology.UniformSpace.HeineCantor
import Definitions.hex_97.hex_ad.Def_NRR_PrimePolyhedron_FoxNeuwirth_ChildMapLocalHomotopy
set_option autoImplicit true
open NRR
open Geometry
open scoped BigOperators
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantCoordinateHomotopy
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantCoordinateHomotopy.childFamilyMap_apply
    {K : Geometry.ConvexBody Plane} {A : Real}
    (hp : Nat.Prime p) (hA : 0 < A)
    (phi : NiceMV (BodySpace K (A / (p : Real))))
    (z : BodySpace K A × SignedInterval) (x : Realization p) :
    childFamilyMap hp hA phi (z, x) = childMap hp hA phi z x := by sorry

attribute [defeq] NRR.FoxNeuwirthOrderComplex.EquivariantCoordinateHomotopy.childFamilyMap_apply
