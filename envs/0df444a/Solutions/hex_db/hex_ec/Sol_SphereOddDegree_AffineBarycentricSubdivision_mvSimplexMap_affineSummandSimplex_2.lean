-- Prove2me | solution 2 for SphereOddDegree.AffineBarycentricSubdivision.mvSimplexMap_affineSummandSimplex
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:33:59.843207+00:00
-- url     : https://prove2.me/submissions/16d6b407-3131-452e-a915-7d06b8063efc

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
variable {X : TopCat.{0}}
theorem solution (n N : ℕ) (σ : singularSimplices X n)
    (ρs : Fin N → Equiv.Perm (Fin (n + 1))) :
    mvSimplexMap (affineSummandSimplex n N σ ρs)
      = (mvSimplexMap σ).comp (affineCompMap n N ρs) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
