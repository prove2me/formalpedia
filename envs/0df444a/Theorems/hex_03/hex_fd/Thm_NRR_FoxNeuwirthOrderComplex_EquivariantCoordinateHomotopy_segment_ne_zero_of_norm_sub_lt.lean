-- Prove2me | Theorems.hex_03.hex_fd.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantCoordinateHomotopy_segment_ne_zero_of_norm_sub_lt
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantCoordinateHomotopy.segment_ne_zero_of_norm_sub_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:20:43.970082+00:00
-- url     : https://prove2.me/theorems/03fd0e49-8788-58eb-a44d-56ccf97a698b
-- title:
--   Equivariant Coordinate Homotopy: segment ne zero of norm sub lt
-- statement:
--   A vector segment stays nonzero when its moving endpoint remains closer than the norm margin.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ChildMapLocalHomotopy.lean#L81-L104
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ChildMapLocalHomotopy.lean#L81-L104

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantCoordinateHomotopy.segment_ne_zero_of_norm_sub_lt
    {v w : Fin p → Real} {m : Real}
    (hm : m ≤ ‖v‖) (hclose : ‖w - v‖ < m)
    (t : Set.Icc (0 : Real) 1) :
    (1 - t.1) • v + t.1 • w ≠ 0 := by sorry
