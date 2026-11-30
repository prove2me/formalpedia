-- Prove2me | Theorems.hex_2b.hex_75.Thm_SphereOddDegree_AlexanderWhitney_singularChainTensorSquareMap_id
-- name    : SphereOddDegree.AlexanderWhitney.singularChainTensorSquareMap_id
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:23:04.033616+00:00
-- url     : https://prove2.me/theorems/2b756a38-f578-42b9-b527-0d76040f3b1d
-- title:
--   Alexander Whitney: singular Chain Tensor Square Map id
-- statement:
--   Functoriality: the chain tensor-square pushforward preserves identities.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitney.lean#L253-L257
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitney.lean#L253-L257

import Definitions.hex_22.hex_52.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductScaffolding
import Mathlib.Data.Finset.NatAntidiagonal
import Definitions.hex_df.hex_d6.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitney
set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree SphereOddDegree.AlexanderWhitney

theorem SphereOddDegree.AlexanderWhitney.singularChainTensorSquareMap_id (R : Type) [CommRing R]
    (M : ModuleCat.{0} R) (X : TopCat.{0}) :
    singularChainTensorSquareMap R M (𝟙 X) = 𝟙 _ := by sorry
