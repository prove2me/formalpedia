-- Prove2me | Theorems.hex_0d.hex_06.Thm_SphereOddDegree_chainGenerator_sub_mem_range_of_path
-- name    : SphereOddDegree.chainGenerator_sub_mem_range_of_path
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:05:59.331866+00:00
-- url     : https://prove2.me/theorems/0d06996b-e12b-5613-a48e-c96e42733732
-- title:
--   Sphere Odd Degree: chain Generator sub mem range of path
-- statement:
--   The Sphere Odd Degree construction uses the chain Generator sub mem range of path property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularH0.lean#L61-L64
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularH0.lean#L61-L64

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

theorem SphereOddDegree.chainGenerator_sub_mem_range_of_path {a b : X} (p : Path a b) :
    chainGenerator ℤ X 0 (pointSimplex X b) - chainGenerator ℤ X 0 (pointSimplex X a)
      ∈ LinearMap.range (singularBoundary ℤ X 0).hom := by sorry
