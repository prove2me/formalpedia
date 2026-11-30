-- Prove2me | Theorems.hex_45.hex_cf.Thm_NRR_FoxNeuwirthOrderComplex_zeroSimplex_nonempty
-- name    : NRR.FoxNeuwirthOrderComplex.zeroSimplex_nonempty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:25:28.152597+00:00
-- url     : https://prove2.me/theorems/45cf3cb2-c9e0-54df-a978-a627fb6bbfa1
-- title:
--   Fox Neuwirth Order Complex: zero Simplex nonempty
-- statement:
--   The order complex is nonempty in dimension zero: every cell supplies a zero-simplex.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrderComplex.lean#L359-L361
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrderComplex.lean#L359-L361

import Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
import Definitions.hex_5d.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplex
set_option autoImplicit true
open NRR
variable {p d m l : Nat}
open NRR.FoxNeuwirthOrderComplex
noncomputable section

theorem NRR.FoxNeuwirthOrderComplex.zeroSimplex_nonempty (p : Nat) :
    Nonempty (Simplex p 0) := by sorry
