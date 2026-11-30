-- Prove2me | Theorems.hex_48.hex_aa.Thm_SphereOddDegree_SphereDegreeSetup_degree_intCast_zmodTwo_eq_one_iff_odd
-- name    : SphereOddDegree.SphereDegreeSetup.degree_intCast_zmodTwo_eq_one_iff_odd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:54:40.483131+00:00
-- url     : https://prove2.me/theorems/48aafab5-5d85-5097-ace2-4468afd5ec33
-- title:
--   Sphere Degree Setup: degree int Cast zmod Two eq one iff odd
-- statement:
--   **Mod-2 comparison.** The reduction of the degree to `ZMod 2` is `1` iff the
--   degree is odd.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/UnconditionalDegree.lean#L163-L166
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/UnconditionalDegree.lean#L163-L166

import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_37.hex_61.Def_NRR_OddSphereDegree_SphereTopHomologyReduction
import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
import Theorems.hex_e6.hex_6e.Thm_SphereOddDegree_SphereOrientation_degree_intCast_zmodTwo_eq_one_iff_odd

set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
open SphereOddDegree.SphereDegreeSetup
variable (S : SphereDegreeSetup)

theorem SphereOddDegree.SphereDegreeSetup.degree_intCast_zmodTwo_eq_one_iff_odd {n : ℕ} (hn : 1 ≤ n)
    (f : C(Sphere n, Sphere n)) :
    ((S.degree hn f : ZMod 2) = 1) ↔ Odd (S.degree hn f) := by sorry
