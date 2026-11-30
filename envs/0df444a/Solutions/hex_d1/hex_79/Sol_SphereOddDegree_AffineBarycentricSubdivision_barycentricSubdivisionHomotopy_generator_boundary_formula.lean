-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionHomotopy_generator_boundary_formula
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:56:31.054361+00:00
-- url     : https://prove2.me/submissions/767d2268-c0c3-4d81-a5d9-80007ef00799

import Definitions.hex_50.hex_27.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionChainMap
import Definitions.hex_5b.hex_4f.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionHomotopyOperator
import Mathlib
import Definitions.hex_65.hex_e3.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionHomotopyFormula
import Theorems.hex_b4.hex_2e.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionHomotopy_boundary_formula

set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
namespace SphereOddDegree.AffineBarycentricSubdivision
theorem _root_.solution (R : Type) [CommRing R]
    (X : TopCat.{0}) (n : ℕ) (σ : singularSimplices X n) :
    (singularBoundary R X n).hom
        ((barycentricSubdivisionHomotopyLinearMap R X n).hom (chainGenerator R X n σ))
      + homotopyBoundaryTerm R X n (chainGenerator R X n σ)
    = chainGenerator R X n σ - (barycentricSubdivisionLinearMap R X n).hom (chainGenerator R X n σ) :=
  barycentricSubdivisionHomotopy_boundary_formula R X n (chainGenerator R X n σ)
end SphereOddDegree.AffineBarycentricSubdivision
