-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.homotopyBoundaryTerm_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:45:00.916734+00:00
-- url     : https://prove2.me/submissions/1f3c947d-bb88-4c5b-a68f-679a27c7945a

import Definitions.hex_50.hex_27.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionChainMap
import Definitions.hex_5b.hex_4f.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionHomotopyOperator
import Mathlib
import Definitions.hex_65.hex_e3.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionHomotopyFormula

set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
namespace SphereOddDegree.AffineBarycentricSubdivision
theorem _root_.solution (R : Type) [CommRing R] (X : TopCat.{0}) (m : ℕ)
    (c : singularChainGroup R X (m+1)) :
    homotopyBoundaryTerm R X (m+1) c
      = (barycentricSubdivisionHomotopyLinearMap R X m).hom
          ((singularBoundary R X m).hom c) := rfl
end SphereOddDegree.AffineBarycentricSubdivision
