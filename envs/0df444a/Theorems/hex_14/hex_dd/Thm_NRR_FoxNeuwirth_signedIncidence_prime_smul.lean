-- Prove2me | Theorems.hex_14.hex_dd.Thm_NRR_FoxNeuwirth_signedIncidence_prime_smul
-- name    : NRR.FoxNeuwirth.signedIncidence_prime_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:21:40.625336+00:00
-- url     : https://prove2.me/theorems/14dd64bf-259e-5881-84d1-40aea000f0b4
-- title:
--   Fox Neuwirth: signed Incidence prime smul
-- statement:
--   Prime-symmetry form of signed incidence covariance.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrientedBoundary.lean#L141-L148
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrientedBoundary.lean#L141-L148

import Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
import Definitions.hex_95.hex_b1.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrientedBoundary
set_option autoImplicit true
open NRR
variable {p : Nat}
open NRR.FoxNeuwirth
noncomputable section

theorem NRR.FoxNeuwirth.signedIncidence_prime_smul
    (hp : Nat.Prime p) (g : PrimeSymmetry hp)
    (a b : BarredPermutation p) :
    signedIncidence (g • a) (g • b) =
      a.orientationTransport (PrimeSymmetry.toPerm hp g) *
        b.orientationTransport (PrimeSymmetry.toPerm hp g) *
          signedIncidence a b := by sorry
