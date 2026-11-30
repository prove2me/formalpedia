-- Prove2me | solution 1 for SphereOddDegree.isZero_subChainComplex_homology_of_contractible
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:04:23.738458+00:00
-- url     : https://prove2.me/submissions/4aa0861d-f17e-44a9-b879-392a6214ece6

import Definitions.hex_5b.hex_c2.Def_NRR_OddSphereDegree_AlgebraicTopology_MayerVietoris
import Definitions.hex_65.hex_e3.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionHomotopyFormula
import Definitions.hex_2a.hex_59.Def_NRR_OddSphereDegree_BallBoundaryLES
import Definitions.hex_7a.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_SubChainSubspaceBridge
import Theorems.hex_c8.hex_72.Thm_P2M_SphereOddDegree_isZero_singularHomology__of_contractibleSpace_37d5703b4fe0


set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open SphereOddDegree.AffineBarycentricSubdivision
noncomputable section
open SphereOddDegree
variable {R : Type} [CommRing R] {X : TopCat.{0}}
namespace SphereOddDegree
theorem _root_.solution
    (X : TopCat.{0}) (S : Set X) [ContractibleSpace S] (n : ℕ) (hn : 1 ≤ n) :
    IsZero ((subChainComplex ℤ X S).homology n) :=
  IsZero.of_iso (isZero_singularHomologyℤ_of_contractibleSpace n hn S)
    (subspaceHomologyIsoℤ X S n)
end SphereOddDegree
