-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivision_homologyMap_eq_id
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:08:20.335574+00:00
-- url     : https://prove2.me/submissions/0e9a257f-2bf2-40a2-899d-5b142ab8ed9b

import Definitions.hex_50.hex_27.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionChainMap
import Definitions.hex_65.hex_e3.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionHomotopyFormula
import Mathlib
import Definitions.hex_1d.hex_d0.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionChainHomotopy
import Theorems.hex_b1.hex_09.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivision_induces_identity_on_homology

set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
set_option linter.deprecated false
namespace SphereOddDegree.AffineBarycentricSubdivision
theorem _root_.solution
    (R : Type) [CommRing R] (X : TopCat.{0}) (n : ℕ) :
    HomologicalComplex.homologyMap (barycentricSubdivisionChainMap R X) n
      = 𝟙 ((singularChainComplex R X).homology n) :=
  barycentricSubdivision_induces_identity_on_homology R X n
end SphereOddDegree.AffineBarycentricSubdivision
