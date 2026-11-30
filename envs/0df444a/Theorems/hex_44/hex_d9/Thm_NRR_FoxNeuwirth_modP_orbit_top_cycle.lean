-- Prove2me | Theorems.hex_44.hex_d9.Thm_NRR_FoxNeuwirth_modP_orbit_top_cycle
-- name    : NRR.FoxNeuwirth.modP_orbit_top_cycle
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:28:24.476508+00:00
-- url     : https://prove2.me/theorems/44d991d6-5c48-585f-ae65-de01325c0dc9
-- title:
--   Fox Neuwirth: mod P orbit top cycle
-- statement:
--   The orbit-level top chain is a cycle modulo every prime.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ModPOrbitCycle.lean#L116-L120
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ModPOrbitCycle.lean#L116-L120

import Mathlib.Data.ZMod.Basic
import Definitions.hex_95.hex_b1.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrientedBoundary
import Definitions.hex_0d.hex_c8.Def_NRR_PrimePolyhedron_FoxNeuwirth_PrimeBoundary
import Definitions.hex_39.hex_39.Def_NRR_PrimePolyhedron_FoxNeuwirth_ModPOrbitCycle
set_option autoImplicit true
open NRR
variable {p : Nat}
open NRR.FoxNeuwirth

theorem NRR.FoxNeuwirth.modP_orbit_top_cycle
    (hp : Nat.Prime p) :
    ∀ a : BarredPermutation p, ∀ s : ProperSplit p,
      (modPOrbitCycleData hp).boundaryCoefficient a s = 0 := by sorry
