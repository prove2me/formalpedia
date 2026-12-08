-- Prove2me | solution 3 for SphereOddDegree.AffineBarycentricSubdivision.mvSimplexMap_affineSummandSimplex
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:29:42.100734+00:00
-- url     : https://prove2.me/submissions/26749c6f-823c-4586-91b3-c29fb7725b33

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold mvSimplexMap; try unfold affineSummandSimplex; try unfold comp; first | rfl | omega | ring | norm_num | simp_all | grind)
