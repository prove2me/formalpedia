-- Prove2me | Theorems.hex_23.hex_9b.Thm_SphereOddDegree_inducedOnRP_pullback_naturality
-- name    : SphereOddDegree.inducedOnRP_pullback_naturality
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:56:42.358821+00:00
-- url     : https://prove2.me/theorems/239b4464-d126-5f6a-9440-d6bac67fa77c
-- title:
--   Sphere Odd Degree: induced On RP pullback naturality
-- statement:
--   **Naturality square of the double cover.** For an odd map `f` with descent
--   `fbar = inducedOnRP f hf`, the cohomology pullbacks fit into the commuting square
--
--   ```text
--   fbar^* ≫ proj^* = proj^* ≫ f^* : H^k(RP n; F₂) ⟶ H^k(S^n; F₂).
--   ```
--
--   This is the cohomological image of the point-set commuting square
--   `inducedOnRP_comp_proj` (`fbar ∘ proj = proj ∘ f`). It is exactly the square the
--   top-class / degree comparison evaluates on the top class.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/InducedOnRPCohomology.lean#L125-L139
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/InducedOnRPCohomology.lean#L125-L139

import Definitions.hex_8a.hex_23.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomology
import Definitions.hex_90.hex_aa.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomologyHomotopyInvariance
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
import Definitions.hex_14.hex_86.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductPowers
import Definitions.hex_ac.hex_2d.Def_NRR_OddSphereDegree_AlgebraicTopology_CohomologyCupProduct
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.inducedOnRP_pullback_naturality {n : ℕ} (f : C(Sphere n, Sphere n)) (hf : IsOddMap f)
    (k : ℕ) :
    inducedOnRPPullback f hf k ≫ projPullback n k
      = projPullback n k ≫ spherePullback f k := by sorry
