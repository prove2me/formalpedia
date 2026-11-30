-- Prove2me | Theorems.hex_01.hex_c3.Thm_P2M_SphereOddDegree_AlexanderWhitney_frontFace_comp___of_gt_c94353ff5c73
-- name    : P2M_SphereOddDegree_AlexanderWhitney_frontFace_comp___of_gt_c94353ff5c73
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:49:41.13171+00:00
-- url     : https://prove2.me/theorems/01c3a7b8-012e-5459-a2ec-8dfa4807df42
-- title:
--   P2 M Sphere Odd Degree Alexander Whitney front Face comp   of gt c94353ff5c73: P2 M Sphere Odd Degree Alexander Whitney front Face comp   of gt c94353ff5c73
-- statement:
--   **Internal front face, `p < k`.** Deleting a vertex `k > p` from `σ` does not
--   disturb the front `p`-block, so the front `p`-face of `d_k σ` equals the front
--   `p`-face of `σ` (now viewed inside the `(p+(q+1))`-simplex `σ`).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitneyFaceMaps.lean#L144-L153
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitneyFaceMaps.lean#L144-L153

import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
import Definitions.hex_78.hex_8a.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyFaceMaps
set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree SphereOddDegree.AlexanderWhitney

theorem P2M_SphereOddDegree_AlexanderWhitney_frontFace_comp___of_gt_c94353ff5c73 (p q : ℕ) (k : Fin (p + q + 2)) (hk : p < k.val) :
    frontFace p q ≫ SimplexCategory.δ k = frontFace p (q + 1) := by sorry

alias «SphereOddDegree».«AlexanderWhitney».«frontFace_comp_δ_of_gt» := P2M_SphereOddDegree_AlexanderWhitney_frontFace_comp___of_gt_c94353ff5c73
