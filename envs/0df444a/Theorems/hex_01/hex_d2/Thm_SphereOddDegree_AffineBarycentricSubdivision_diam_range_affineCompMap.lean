-- Prove2me | Theorems.hex_01.hex_d2.Thm_SphereOddDegree_AffineBarycentricSubdivision_diam_range_affineCompMap
-- name    : SphereOddDegree.AffineBarycentricSubdivision.diam_range_affineCompMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:16:10.533778+00:00
-- url     : https://prove2.me/theorems/01d26bf6-2bdc-541c-ac9e-34c06a040b5b
-- title:
--   Affine Barycentric Subdivision: diam range affine Comp Map
-- statement:
--   The Affine Barycentric Subdivision construction uses the diam range affine Comp Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/IteratedSubdivisionSmallSimplex.lean#L175-L179
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/IteratedSubdivisionSmallSimplex.lean#L175-L179

import Definitions.hex_40.hex_39.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallChains
import Definitions.hex_58.hex_33.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionDiameter
import Definitions.hex_b7.hex_f4.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionIter
import Definitions.hex_71.hex_b9.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularSimplexLebesgueNumber
import Mathlib
import Definitions.hex_bc.hex_81.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallSimplex
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.deprecated false
open scoped BigOperators
open CategoryTheory AlgebraicTopology Finset
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree.BarycentricSubdivisionDiameter
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision

theorem SphereOddDegree.AffineBarycentricSubdivision.diam_range_affineCompMap (n N : ℕ) (ρs : Fin N → Equiv.Perm (Fin (n + 1))) :
    Metric.diam (Set.range (affineCompMap n N ρs))
      = Metric.diam (Set.range (iterVertices n N ρs (stdVerts n))) := by sorry
