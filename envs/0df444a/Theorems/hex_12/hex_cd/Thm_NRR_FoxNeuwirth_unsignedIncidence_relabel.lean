-- Prove2me | Theorems.hex_12.hex_cd.Thm_NRR_FoxNeuwirth_unsignedIncidence_relabel
-- name    : NRR.FoxNeuwirth.unsignedIncidence_relabel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:21:21.549537+00:00
-- url     : https://prove2.me/theorems/12cd9590-71df-58bd-a12e-0415faf3ae4c
-- title:
--   Fox Neuwirth: unsigned Incidence relabel
-- statement:
--   The unsigned incidence relation is invariant under relabelling.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrientedBoundary.lean#L85-L89
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrientedBoundary.lean#L85-L89

import Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
import Definitions.hex_95.hex_b1.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrientedBoundary
set_option autoImplicit true
open NRR
variable {p : Nat}
open NRR.FoxNeuwirth
noncomputable section

theorem NRR.FoxNeuwirth.unsignedIncidence_relabel
    (sigma : Equiv.Perm (Fin p)) (a b : BarredPermutation p) :
    unsignedIncidence (a.relabel sigma) (b.relabel sigma) =
      unsignedIncidence a b := by sorry
