-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.exists_diam_range_affineCompMap_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:33:53.818777+00:00
-- url     : https://prove2.me/submissions/e54d1801-bf5a-47b3-ad24-b1668923e066

import Definitions.hex_40.hex_39.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallChains
import Definitions.hex_58.hex_33.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionDiameter
import Definitions.hex_b7.hex_f4.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionIter
import Definitions.hex_71.hex_b9.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularSimplexLebesgueNumber
import Mathlib
import Definitions.hex_bc.hex_81.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallSimplex
import Theorems.hex_01.hex_d2.Thm_SphereOddDegree_AffineBarycentricSubdivision_diam_range_affineCompMap
import Theorems.hex_10.hex_b0.Thm_SphereOddDegree_BarycentricSubdivisionDiameter_exists_iteratedSubdivision_affine_diameter_lt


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
namespace SphereOddDegree.AffineBarycentricSubdivision
theorem _root_.solution (n : ℕ) (eps : ℝ) (heps : 0 < eps) :
    ∃ N : ℕ, ∀ ρs : Fin N → Equiv.Perm (Fin (n + 1)),
      Metric.diam (Set.range (affineCompMap n N ρs)) < eps := by
  obtain ⟨N, hN⟩ := exists_iteratedSubdivision_affine_diameter_lt n eps heps
  exact ⟨N, fun ρs => by rw [diam_range_affineCompMap]; exact hN ρs⟩
end SphereOddDegree.AffineBarycentricSubdivision
