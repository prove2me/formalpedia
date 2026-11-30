-- Prove2me | Theorems.hex_25.hex_17.Thm_SphereOddDegree_proj_pullback_antipodal
-- name    : SphereOddDegree.proj_pullback_antipodal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:18:00.861789+00:00
-- url     : https://prove2.me/theorems/2517a0ea-babb-5ce3-8e53-5b8c91c67170
-- title:
--   Sphere Odd Degree: proj pullback antipodal
-- statement:
--   The nontrivial deck transformation (the antipodal map) acts trivially on the
--   image of `proj^*`: `proj^* ≫ antipodal^* = proj^*`. This is the cohomological
--   form of `proj_comp_antipodal` (`proj n ∘ antipodal n = proj n`).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/InducedOnRPCohomology.lean#L144-L155
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/InducedOnRPCohomology.lean#L144-L155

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

theorem SphereOddDegree.proj_pullback_antipodal {n : ℕ} (k : ℕ) :
    projPullback n k ≫ spherePullback (antipodal n) k = projPullback n k := by sorry
