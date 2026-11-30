-- Prove2me | Theorems.hex_27.hex_bc.Thm_NRR_OrbitRepresentativeData_orbitSum_congr
-- name    : NRR.OrbitRepresentativeData.orbitSum_congr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:33:54.743131+00:00
-- url     : https://prove2.me/theorems/27bcdb5f-e5eb-5c6c-ac93-d8dcd62b77fe
-- title:
--   Orbit Representative Data: orbit Sum congr
-- statement:
--   Orbit sums depend only on the values at representatives.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrbitRepresentatives.lean#L35-L40
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrbitRepresentatives.lean#L35-L40

import Definitions.hex_ff.hex_48.Def_NRR_PrimePolyhedron_FoxNeuwirth_CellularCycle
import Definitions.hex_56.hex_a9.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrbitRepresentatives
set_option autoImplicit true
open NRR
open scoped BigOperators
open NRR.OrbitRepresentativeData
variable {G X R : Type*}
  [Group G] [MulAction G X] [Fintype G] [Fintype X]
  [DecidableEq X] [CommRing R]

theorem NRR.OrbitRepresentativeData.orbitSum_congr
    (D : OrbitRepresentativeData G X) {f g : X → R}
    (h : ∀ x ∈ D.representatives, f x = g x) :
    D.orbitSum f = D.orbitSum g := by sorry
