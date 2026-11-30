-- Prove2me | Theorems.hex_1d.hex_22.Thm_NRR_FoxNeuwirthOrderComplex_MaximalFlagCode_deletionCoefficient_eq_codedDeletionCoefficient
-- name    : NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.deletionCoefficient_eq_codedDeletionCoefficient
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:48:54.462375+00:00
-- url     : https://prove2.me/theorems/1d22dd4a-23b3-51b9-917c-e19ffe612246
-- title:
--   Maximal Flag Code: deletion Coefficient eq coded Deletion Coefficient
-- statement:
--   Reindex an actual fixed-position simplicial source sum by maximal-flag codes.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagSourceCancellation.lean#L197-L229
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagSourceCancellation.lean#L197-L229

import Definitions.hex_85.hex_31.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagBridge
import Definitions.hex_56.hex_2f.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopFlagTerminalCancellation
import Definitions.hex_8a.hex_3e.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricFiniteCancellation
import Definitions.hex_e1.hex_ba.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagSourceCancellation
set_option autoImplicit true
open NRR
open scoped BigOperators
open SphereOddDegree.AffineBarycentricSubdivision
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.MaximalFlagCode
open TopFlagSubdivision
set_option maxHeartbeats 2000000

theorem NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.deletionCoefficient_eq_codedDeletionCoefficient
    (hp : Nat.Prime p)
    (henc : CompleteEncoding hp)
    (target : Simplex p (p - 2))
    (k : Fin ((p - 2) + 2)) :
    TopFlagSubdivision.deletionCoefficient hp target k =
      codedDeletionCoefficient hp target k := by sorry
