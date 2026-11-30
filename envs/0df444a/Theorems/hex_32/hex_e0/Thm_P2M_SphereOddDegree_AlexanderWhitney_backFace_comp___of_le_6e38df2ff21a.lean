-- Prove2me | Theorems.hex_32.hex_e0.Thm_P2M_SphereOddDegree_AlexanderWhitney_backFace_comp___of_le_6e38df2ff21a
-- name    : P2M_SphereOddDegree_AlexanderWhitney_backFace_comp___of_le_6e38df2ff21a
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:55:54.027035+00:00
-- url     : https://prove2.me/theorems/32e06752-00f0-5b33-8e66-79b222b576dd
-- title:
--   P2 M Sphere Odd Degree Alexander Whitney back Face comp   of le 6e38df2ff21a: P2 M Sphere Odd Degree Alexander Whitney back Face comp   of le 6e38df2ff21a
-- statement:
--   **Internal back face, `k ≤ p`.** Deleting a vertex `k ≤ p` from `σ` does not
--   disturb the back `q`-block (its vertices are `≥ p`), so the back `q`-face of
--   `d_k σ` equals the back `q`-face of `σ` with the block shifted by one
--   (`backFace (p+1) q`), up to the degree cast.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitneyFaceMaps.lean#L159-L166
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitneyFaceMaps.lean#L159-L166

import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
import Definitions.hex_78.hex_8a.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyFaceMaps
set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree SphereOddDegree.AlexanderWhitney

theorem P2M_SphereOddDegree_AlexanderWhitney_backFace_comp___of_le_6e38df2ff21a (p q : ℕ) (k : Fin (p + q + 2)) (hk : k.val ≤ p) :
    backFace p q ≫ SimplexCategory.δ k
      = backFace (p + 1) q ≫ awCastLeft p q := by sorry

alias «SphereOddDegree».«AlexanderWhitney».«backFace_comp_δ_of_le» := P2M_SphereOddDegree_AlexanderWhitney_backFace_comp___of_le_6e38df2ff21a
