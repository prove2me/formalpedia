-- Prove2me | Theorems.hex_43.hex_2f.Thm_SphereOddDegree_AffineBarycentricSubdivision_singularChainMap_comp
-- name    : SphereOddDegree.AffineBarycentricSubdivision.singularChainMap_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:49:10.970082+00:00
-- url     : https://prove2.me/theorems/432fb932-82c4-5cad-9bae-47d88f65d992
-- title:
--   Affine Barycentric Subdivision: singular Chain Map comp
-- statement:
--   The Affine Barycentric Subdivision construction uses the singular Chain Map comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionHomotopyFormula.lean#L18-L21
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionHomotopyFormula.lean#L18-L21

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

theorem SphereOddDegree.AffineBarycentricSubdivision.singularChainMap_comp (R : Type) [CommRing R] {X Y Z : TopCat.{0}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    singularChainMap R (f ≫ g) n = singularChainMap R f n ≫ singularChainMap R g n := by sorry
