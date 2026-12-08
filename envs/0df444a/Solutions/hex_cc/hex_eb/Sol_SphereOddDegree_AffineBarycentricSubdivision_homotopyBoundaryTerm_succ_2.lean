-- Prove2me | solution 2 for SphereOddDegree.AffineBarycentricSubdivision.homotopyBoundaryTerm_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:24:18.158579+00:00
-- url     : https://prove2.me/submissions/5fbb7a2e-31fe-4129-97d3-3b431cf865eb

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
theorem solution (R : Type) [CommRing R] (X : TopCat.{0}) (m : ℕ)
    (c : singularChainGroup R X (m+1)) :
    homotopyBoundaryTerm R X (m+1) c
      = (barycentricSubdivisionHomotopyLinearMap R X m).hom
          ((singularBoundary R X m).hom c) := by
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
  | (try unfold barycentricSubdivisionHomotopyLinearMap; try unfold singularBoundary; first | rfl | omega | ring | norm_num | simp_all | grind)
