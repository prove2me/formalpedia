-- Prove2me | Theorems.hex_2b.hex_d3.Thm_SphereOddDegree_pointSimplex_singularSimplex
-- name    : SphereOddDegree.pointSimplex_singularSimplex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:06:00.470501+00:00
-- url     : https://prove2.me/theorems/2bd308d3-71c2-54f1-8b3d-ffe016a26655
-- title:
--   Sphere Odd Degree: point Simplex singular Simplex
-- statement:
--   The Sphere Odd Degree construction uses the point Simplex singular Simplex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularH0.lean#L66-L72
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularH0.lean#L66-L72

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

theorem SphereOddDegree.pointSimplex_singularSimplex (σ : singularSimplices X 0) :
    pointSimplex X ((singularSimplexAsContinuousMap X 0 σ) (stdSimplex.vertex 0)) = σ := by sorry
