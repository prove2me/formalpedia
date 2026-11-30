-- Prove2me | Theorems.hex_3f.hex_20.Thm_SphereOddDegree_AffineBarycentricSubdivision_singularChainMap_boundary_apply
-- name    : SphereOddDegree.AffineBarycentricSubdivision.singularChainMap_boundary_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:52:32.836135+00:00
-- url     : https://prove2.me/theorems/3f209797-40b5-5783-8371-7ef4504bb31b
-- title:
--   Affine Barycentric Subdivision: singular Chain Map boundary apply
-- statement:
--   The Affine Barycentric Subdivision construction uses the singular Chain Map boundary apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionHomotopyFormula.lean#L181-L187
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionHomotopyFormula.lean#L181-L187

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

theorem SphereOddDegree.AffineBarycentricSubdivision.singularChainMap_boundary_apply (R : Type) [CommRing R] {X Y : TopCat.{0}}
    (f : X ⟶ Y) (n : ℕ) (c : singularChainGroup R X (n+1)) :
    (singularBoundary R Y n).hom ((singularChainMap R f (n+1)).hom c)
      = (singularChainMap R f n).hom ((singularBoundary R X n).hom c) := by sorry
