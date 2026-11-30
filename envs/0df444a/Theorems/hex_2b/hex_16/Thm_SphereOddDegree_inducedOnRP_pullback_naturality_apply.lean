-- Prove2me | Theorems.hex_2b.hex_16.Thm_SphereOddDegree_inducedOnRP_pullback_naturality_apply
-- name    : SphereOddDegree.inducedOnRP_pullback_naturality_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:14:31.487111+00:00
-- url     : https://prove2.me/theorems/2b16db87-b5b1-5ddc-bb9b-937d5327235a
-- title:
--   Sphere Odd Degree: induced On RP pullback naturality apply
-- statement:
--   **Element-level naturality square of the double cover** at degree `k`.
--   Applying the morphism identity `inducedOnRP_pullback_naturality` to a cohomology
--   class `a ∈ Hᵏ(RPⁿ; F₂)` gives
--
--   ```text
--   proj^*(fbar^* a) = f^*(proj^* a) in Hᵏ(Sⁿ; F₂).
--   ```
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/FinalOddMapComparison.lean#L31-L37
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/FinalOddMapComparison.lean#L31-L37

import Definitions.hex_29.hex_88.Def_NRR_OddSphereDegree_RPnTopClassAlphaPower
import Definitions.hex_82.hex_0f.Def_NRR_OddSphereDegree_RPnCohomologyRingBridge
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_d0.hex_83.Def_NRR_OddSphereDegree_ConstructRPAlpha
import Definitions.hex_31.hex_86.Def_NRR_OddSphereDegree_FinalOddMapComparison
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree

theorem SphereOddDegree.inducedOnRP_pullback_naturality_apply {n : ℕ} (f : C(Sphere n, Sphere n))
    (hf : IsOddMap f) (k : ℕ) (a : rpCohomology n k) :
    projPullback n k (inducedOnRPPullback f hf k a)
      = spherePullback f k (projPullback n k a) := by sorry
