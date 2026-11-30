-- Prove2me | Theorems.hex_1e.hex_16.Thm_P2M_SphereOddDegree_AlexanderWhitney_backFace_comp___of_gt_11ced5ae054b
-- name    : P2M_SphereOddDegree_AlexanderWhitney_backFace_comp___of_gt_11ced5ae054b
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:51:31.076684+00:00
-- url     : https://prove2.me/theorems/1e16a025-33d1-5fb3-bdd6-b24dcf2e07f0
-- title:
--   P2 M Sphere Odd Degree Alexander Whitney back Face comp   of gt 11ced5ae054b: P2 M Sphere Odd Degree Alexander Whitney back Face comp   of gt 11ced5ae054b
-- statement:
--   **Internal back face, `p < k`.** Deleting a vertex `k > p` from `σ` and then
--   taking the back `q`-face is the same as taking the back `q`-face of the
--   `(p+(q+1))`-simplex `σ` and then deleting vertex `k - p` (reindexed into
--   `⦋q⦌ ⟶ ⦋q+1⦌`).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitneyFaceMaps.lean#L172-L186
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitneyFaceMaps.lean#L172-L186

import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
import Definitions.hex_78.hex_8a.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyFaceMaps
set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree SphereOddDegree.AlexanderWhitney

theorem P2M_SphereOddDegree_AlexanderWhitney_backFace_comp___of_gt_11ced5ae054b (p q : ℕ) (k : Fin (p + q + 2)) (hk : p < k.val) :
    backFace p q ≫ SimplexCategory.δ k
      = SimplexCategory.δ (⟨k.val - p, by have := k.isLt; omega⟩ : Fin (q + 2))
          ≫ backFace p (q + 1) := by sorry

alias «SphereOddDegree».«AlexanderWhitney».«backFace_comp_δ_of_gt» := P2M_SphereOddDegree_AlexanderWhitney_backFace_comp___of_gt_11ced5ae054b
