-- Prove2me | Theorems.hex_35.hex_70.Thm_SphereOddDegree_faceSimplex_pathSimplex_1
-- name    : SphereOddDegree.faceSimplex_pathSimplex_1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:05:47.295277+00:00
-- url     : https://prove2.me/theorems/357032de-51dc-5b9c-a82e-bb3105ba8749
-- title:
--   Sphere Odd Degree: face Simplex path Simplex 1
-- statement:
--   The Sphere Odd Degree construction uses the face Simplex path Simplex 1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularH0.lean#L41-L47
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularH0.lean#L41-L47

import Definitions.hex_7a.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_SubChainSubspaceBridge
import Definitions.hex_f8.hex_ea.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionCone
import Definitions.hex_59.hex_68.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularH0
set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
noncomputable section
open SphereOddDegree
variable {X : TopCat.{0}}

theorem SphereOddDegree.faceSimplex_pathSimplex_1 {a b : X} (p : Path a b) :
    AlexanderWhitney.faceSimplex X 0 1 (pathSimplex p) = pointSimplex X a := by sorry
