-- Prove2me | Theorems.hex_36.hex_74.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantCoordinateHomotopy_exists_childMap_norm_margin
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantCoordinateHomotopy.exists_childMap_norm_margin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:20:29.465978+00:00
-- url     : https://prove2.me/theorems/36742354-4b5a-5dbb-9765-5a3f0131d0ab
-- title:
--   Equivariant Coordinate Homotopy: exists child Map norm margin
-- statement:
--   Uniform positive norm margin of one frozen zero-free child map.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ChildMapLocalHomotopy.lean#L44-L52
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ChildMapLocalHomotopy.lean#L44-L52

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantCoordinateHomotopy.exists_childMap_norm_margin
    {K : Geometry.ConvexBody Plane} {A : Real}
    (hp : Nat.Prime p) (hA : 0 < A)
    (phi : NiceMV (BodySpace K (A / (p : Real))))
    (z : BodySpace K A × SignedInterval)
    (hz : z ∈ ((orderComplexModel hp).projectedAllChildrenZeroSet hA phi)ᶜ) :
    ∃ m : Real, 0 < m ∧ ∀ x : Realization p, m ≤ ‖childMap hp hA phi z x‖ := by sorry
