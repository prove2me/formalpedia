-- Prove2me | Theorems.hex_0c.hex_f5.Thm_SphereOddDegree_faceSimplex_pathSimplex_0
-- name    : SphereOddDegree.faceSimplex_pathSimplex_0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:05:26.473694+00:00
-- url     : https://prove2.me/theorems/0cf579a0-73a3-51da-b410-493ac8de82ba
-- title:
--   Sphere Odd Degree: face Simplex path Simplex 0
-- statement:
--   The Sphere Odd Degree construction uses the face Simplex path Simplex 0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularH0.lean#L33-L39
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularH0.lean#L33-L39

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

theorem SphereOddDegree.faceSimplex_pathSimplex_0 {a b : X} (p : Path a b) :
    AlexanderWhitney.faceSimplex X 0 0 (pathSimplex p) = pointSimplex X b := by sorry
