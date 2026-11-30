-- Prove2me | Theorems.hex_1c.hex_b9.Thm_NRR_BarredPermutation_orientationTransport_mul_orientationSign
-- name    : NRR.BarredPermutation.orientationTransport_mul_orientationSign
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:19:59.336763+00:00
-- url     : https://prove2.me/theorems/1cb9130e-d759-5762-a954-cd26692d9237
-- title:
--   Barred Permutation: orientation Transport mul orientation Sign
-- statement:
--   Transport followed by the old orientation gives the relabelled orientation.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/Orientation.lean#L75-L84
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/Orientation.lean#L75-L84

import Definitions.hex_c1.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_BarredPermutation
import Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
set_option autoImplicit true
open NRR
variable {p : Nat}
open NRR.BarredPermutation

theorem NRR.BarredPermutation.orientationTransport_mul_orientationSign
    (sigma : Equiv.Perm (Fin p)) (c : BarredPermutation p) :
    c.orientationTransport sigma * c.orientationSign =
      (c.relabel sigma).orientationSign := by sorry
