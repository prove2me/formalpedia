-- Prove2me | Theorems.hex_15.hex_f3.Thm_SphereOddDegree_oddMap_degree_odd_of_modTwoTopClassComparison
-- name    : SphereOddDegree.oddMap_degree_odd_of_modTwoTopClassComparison
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:17:13.34063+00:00
-- url     : https://prove2.me/theorems/15f320bb-449b-5caa-b4c1-0e3ad05469fe
-- title:
--   Sphere Odd Degree: odd Map degree odd of mod Two Top Class Comparison
-- statement:
--   **Final odd-map degree theorem from the single packaged comparison.** Given
--   the one named input `ModTwoTopClassComparison e`, every odd self-map `f` of `Sⁿ`
--   that (via a fixed nonzero RPⁿ top class `a`) fixes the nonzero sphere top class
--   has **odd** integer degree. The proof uses only the proved unconditional core
--   `spherePullback_fixes_projPullback` and the proved parity bridge — there is **no
--   extra parity assumption**, exactly as required by the acceptance criterion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/FinalOddMapComparison.lean#L256-L264
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/FinalOddMapComparison.lean#L256-L264

import Definitions.hex_29.hex_88.Def_NRR_OddSphereDegree_RPnTopClassAlphaPower
import Definitions.hex_82.hex_0f.Def_NRR_OddSphereDegree_RPnCohomologyRingBridge
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_d0.hex_83.Def_NRR_OddSphereDegree_ConstructRPAlpha
import Definitions.hex_31.hex_86.Def_NRR_OddSphereDegree_FinalOddMapComparison
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree

theorem SphereOddDegree.oddMap_degree_odd_of_modTwoTopClassComparison {n : ℕ}
    (e : SphereTopHomologyIso n) (hcmp : ModTwoTopClassComparison e)
    (f : C(Sphere n, Sphere n)) (hf : IsOddMap f) (a : rpCohomology n n)
    (hfix : inducedOnRPPullback f hf n a = a)
    (hne : projPullback n n a ≠ 0) :
    Odd (degreeOfIso e f) := by sorry
