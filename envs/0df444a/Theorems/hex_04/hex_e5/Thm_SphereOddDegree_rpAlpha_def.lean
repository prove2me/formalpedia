-- Prove2me | Theorems.hex_04.hex_e5.Thm_SphereOddDegree_rpAlpha_def
-- name    : SphereOddDegree.rpAlpha_def
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:09:58.236692+00:00
-- url     : https://prove2.me/theorems/04e51708-a420-4fba-a200-22b03ac77c9f
-- title:
--   Sphere Odd Degree: rp Alpha def
-- statement:
--   `rpAlpha n m` is the class produced by the universal coefficient surjection
--   from the monodromy functional `m.g`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/ConstructRPAlpha.lean#L77-L78
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/ConstructRPAlpha.lean#L77-L78

import Definitions.hex_e4.hex_80.Def_NRR_OddSphereDegree_AlgebraicTopology_KroneckerNaturality
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Definitions.hex_e9.hex_8d.Def_NRR_OddSphereDegree_MonodromyCharacter
import Definitions.hex_d0.hex_83.Def_NRR_OddSphereDegree_ConstructRPAlpha
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.rpAlpha_def (n : ℕ) (m : MonodromyFunctional n) :
    rpAlpha n m = rpAlphaOfFunctional n m.g := by sorry
