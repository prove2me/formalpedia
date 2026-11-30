-- Prove2me | Theorems.hex_47.hex_03.Thm_SphereOddDegree_sphereTopHomologyIso_unconditional_eq
-- name    : SphereOddDegree.sphereTopHomologyIso_unconditional_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:20:29.17739+00:00
-- url     : https://prove2.me/theorems/47030897-d9a4-52b1-9ef7-a07f3f0638c9
-- title:
--   Sphere Odd Degree: sphere Top Homology Iso unconditional eq
-- statement:
--   The Sphere Odd Degree construction uses the sphere Top Homology Iso unconditional eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SphereOrientationPosFromMV.lean#L60-L62
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SphereOrientationPosFromMV.lean#L60-L62

import Definitions.hex_ce.hex_95.Def_NRR_OddSphereDegree_AlgebraicTopology_SphereSuspensionTowerFromMV
import Definitions.hex_53.hex_74.Def_NRR_OddSphereDegree_AlgebraicTopology_SphereOrientationPosFromMV
set_option autoImplicit true
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.sphereTopHomologyIso_unconditional_eq (n : ℕ) (hn : 1 ≤ n) :
    sphereTopHomologyIso_unconditional n hn =
      sphereOrientationPos_unconditional.iso n hn := by sorry

attribute [defeq] SphereOddDegree.sphereTopHomologyIso_unconditional_eq
