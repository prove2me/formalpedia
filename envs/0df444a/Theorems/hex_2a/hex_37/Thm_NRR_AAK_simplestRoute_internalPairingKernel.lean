-- Prove2me | Theorems.hex_2a.hex_37.Thm_NRR_AAK_simplestRoute_internalPairingKernel
-- name    : NRR.AAK.simplestRoute_internalPairingKernel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:50:20.540684+00:00
-- url     : https://prove2.me/theorems/2a37a91a-e610-5c69-9cb1-c09cc10ffff8
-- title:
--   AAK: simplest Route internal Pairing Kernel
-- statement:
--   The explicit sign-reversing internal pairing kernel is available.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagCode.lean#L266-L270
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagCode.lean#L266-L270

import Definitions.hex_56.hex_2f.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopFlagTerminalCancellation
import Definitions.hex_9f.hex_72.Def_NRR_OddSphereDegree_AlgebraicTopology_PermSignAdjacentSwap
import Definitions.hex_d5.hex_d5.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagCode
set_option autoImplicit true
open NRR
open SphereOddDegree.AffineBarycentricSubdivision
variable {p : Nat}
open NRR.AAK

theorem NRR.AAK.simplestRoute_internalPairingKernel :
    ∀ {p : Nat} (hp : Nat.Prime p),
      Function.Involutive
        (FoxNeuwirthOrderComplex.MaximalFlagCode.bottomPartner hp) := by sorry
