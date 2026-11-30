-- Prove2me | Theorems.hex_15.hex_da.Thm_SphereOddDegree_SphereDegreeSetup_degree_comp
-- name    : SphereOddDegree.SphereDegreeSetup.degree_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:31:44.110023+00:00
-- url     : https://prove2.me/theorems/15da77a8-781a-59f1-8da4-17783234d394
-- title:
--   Sphere Degree Setup: degree comp
-- statement:
--   The degree is multiplicative: `degree (g ∘ f) = degree g * degree f`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/UnconditionalDegree.lean#L63-L65
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/UnconditionalDegree.lean#L63-L65

import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_37.hex_61.Def_NRR_OddSphereDegree_SphereTopHomologyReduction
import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
import Theorems.hex_c6.hex_43.Thm_SphereOddDegree_SphereOrientationPos_degree_comp
import Theorems.hex_bb.hex_03.Thm_SphereOddDegree_SphereOrientation_degree_comp

set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
open SphereOddDegree.SphereDegreeSetup
variable (S : SphereDegreeSetup)

theorem SphereOddDegree.SphereDegreeSetup.degree_comp {n : ℕ} (hn : 1 ≤ n) (f g : C(Sphere n, Sphere n)) :
    S.degree hn (g.comp f) = S.degree hn g * S.degree hn f := by sorry
