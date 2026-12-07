-- Prove2me | solution 2 for SphereOddDegree.AffineBarycentricSubdivision.affineCompLinear_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:43:03.734458+00:00
-- url     : https://prove2.me/submissions/09a52499-5e92-4858-b9e5-e22fbca15aa9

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
theorem solution (n N : ℕ) (ρs : Fin (N + 1) → Equiv.Perm (Fin (n + 1))) :
    affineCompLinear n (N + 1) ρs
      = (affineCompLinear n N (fun i => ρs i.castSucc)).comp
          (affineSubdivLinear n (ρs (Fin.last N))) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
