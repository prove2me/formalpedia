-- Prove2me | Theorems.hex_00.hex_04.Thm_SphereOddDegree_AlexanderWhitney_backFace_injective
-- name    : SphereOddDegree.AlexanderWhitney.backFace_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:58:30.408031+00:00
-- url     : https://prove2.me/theorems/00047229-e414-45c6-8a1d-92c25f2df9c4
-- title:
--   Alexander Whitney: back Face injective
-- statement:
--   The back face map is injective on vertices.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitney.lean#L127-L133
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitney.lean#L127-L133

import Definitions.hex_22.hex_52.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductScaffolding
import Mathlib.Data.Finset.NatAntidiagonal
import Definitions.hex_df.hex_d6.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitney
set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree SphereOddDegree.AlexanderWhitney

theorem SphereOddDegree.AlexanderWhitney.backFace_injective (p q : ℕ) :
    Function.Injective (backFace p q).toOrderHom := by sorry
