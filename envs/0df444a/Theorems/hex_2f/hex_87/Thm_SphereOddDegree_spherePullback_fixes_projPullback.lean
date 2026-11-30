-- Prove2me | Theorems.hex_2f.hex_87.Thm_SphereOddDegree_spherePullback_fixes_projPullback
-- name    : SphereOddDegree.spherePullback_fixes_projPullback
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:09:07.001878+00:00
-- url     : https://prove2.me/theorems/2f872934-6a75-5a10-8994-a7d6f23bc3c1
-- title:
--   Sphere Odd Degree: sphere Pullback fixes proj Pullback
-- statement:
--   **`f^*` fixes the pulled-back top class.** If the descended odd map `fbar`
--   fixes a top class `a ∈ Hⁿ(RPⁿ; F₂)` (`fbar^* a = a`), then the sphere self-map
--   `f` fixes its image `proj^* a ∈ Hⁿ(Sⁿ; F₂)` under the double-cover pullback:
--
--   ```text
--   f^*(proj^* a) = proj^* a.
--   ```
--
--   This is the genuine, unconditional cohomological core of the comparison: it is
--   the push of `fbar^*(αⁿ) = αⁿ` across the double-cover naturality square.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/FinalOddMapComparison.lean#L49-L55
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/FinalOddMapComparison.lean#L49-L55

import Definitions.hex_29.hex_88.Def_NRR_OddSphereDegree_RPnTopClassAlphaPower
import Definitions.hex_82.hex_0f.Def_NRR_OddSphereDegree_RPnCohomologyRingBridge
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_d0.hex_83.Def_NRR_OddSphereDegree_ConstructRPAlpha
import Definitions.hex_31.hex_86.Def_NRR_OddSphereDegree_FinalOddMapComparison
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree

theorem SphereOddDegree.spherePullback_fixes_projPullback {n : ℕ} (f : C(Sphere n, Sphere n))
    (hf : IsOddMap f) (a : rpCohomology n n)
    (ha : inducedOnRPPullback f hf n a = a) :
    spherePullback f n (projPullback n n a) = projPullback n n a := by sorry
