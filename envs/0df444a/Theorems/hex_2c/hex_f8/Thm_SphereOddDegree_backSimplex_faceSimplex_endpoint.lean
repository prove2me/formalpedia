-- Prove2me | Theorems.hex_2c.hex_f8.Thm_SphereOddDegree_backSimplex_faceSimplex_endpoint
-- name    : SphereOddDegree.backSimplex_faceSimplex_endpoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:49:04.702131+00:00
-- url     : https://prove2.me/theorems/2cf874e7-a75c-55ae-9cf6-187fa213dc54
-- title:
--   Sphere Odd Degree: back Simplex face Simplex endpoint
-- statement:
--   **Back endpoint identity (simplex level).** The bottom boundary face of the
--   back `(q+1)`-face of `σ` recovers the back `q`-face of the cast simplex.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitneyChainMap.lean#L215-L221
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitneyChainMap.lean#L215-L221

import Definitions.hex_78.hex_8a.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyFaceMaps
import Definitions.hex_12.hex_84.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyChainMap
set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree.AlexanderWhitney
open SphereOddDegree

theorem SphereOddDegree.backSimplex_faceSimplex_endpoint (X : TopCat.{0}) (p q : ℕ)
    (σ : (TopCat.toSSet.obj X).obj (Opposite.op (⦋p + q + 1⦌ : SimplexCategory))) :
    faceSimplex X q 0 (backSimplex X p (q + 1) σ)
      = backSimplex X (p + 1) q (awCastSimplex X p q σ) := by sorry
