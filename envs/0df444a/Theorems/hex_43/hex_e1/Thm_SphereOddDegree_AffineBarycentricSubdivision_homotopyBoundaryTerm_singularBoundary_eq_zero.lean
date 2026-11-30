-- Prove2me | Theorems.hex_43.hex_e1.Thm_SphereOddDegree_AffineBarycentricSubdivision_homotopyBoundaryTerm_singularBoundary_eq_zero
-- name    : SphereOddDegree.AffineBarycentricSubdivision.homotopyBoundaryTerm_singularBoundary_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:11:22.27882+00:00
-- url     : https://prove2.me/theorems/43e1deb4-6f60-5dcc-8946-a6b2b1235d18
-- title:
--   Affine Barycentric Subdivision: homotopy Boundary Term singular Boundary eq zero
-- statement:
--   The Affine Barycentric Subdivision construction uses the homotopy Boundary Term singular Boundary eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionHomotopyFormula.lean#L189-L195
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionHomotopyFormula.lean#L189-L195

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

theorem SphereOddDegree.AffineBarycentricSubdivision.homotopyBoundaryTerm_singularBoundary_eq_zero (R : Type) [CommRing R] (X : TopCat.{0})
    (n : ℕ) (c : singularChainGroup R X (n+1)) :
    homotopyBoundaryTerm R X n ((singularBoundary R X n).hom c) = 0 := by sorry
