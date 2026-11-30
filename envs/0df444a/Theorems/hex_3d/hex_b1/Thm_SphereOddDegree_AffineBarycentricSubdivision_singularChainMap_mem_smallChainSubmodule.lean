-- Prove2me | Theorems.hex_3d.hex_b1.Thm_SphereOddDegree_AffineBarycentricSubdivision_singularChainMap_mem_smallChainSubmodule
-- name    : SphereOddDegree.AffineBarycentricSubdivision.singularChainMap_mem_smallChainSubmodule
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:17:20.506865+00:00
-- url     : https://prove2.me/theorems/3db13bbd-f8e2-51f6-a370-37c303b10c33
-- title:
--   Affine Barycentric Subdivision: singular Chain Map mem small Chain Submodule
-- statement:
--   The Affine Barycentric Subdivision construction uses the singular Chain Map mem small Chain Submodule property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/IteratedSubdivisionHomotopySmall.lean#L86-L103
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/IteratedSubdivisionHomotopySmall.lean#L86-L103

import Definitions.hex_f4.hex_dd.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallChains
import Definitions.hex_b7.hex_f4.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionIter
import Mathlib
import Definitions.hex_74.hex_1d.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionHomotopySmall
set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Limits
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
variable {X : TopCat.{0}}

theorem SphereOddDegree.AffineBarycentricSubdivision.singularChainMap_mem_smallChainSubmodule (R : Type) [CommRing R]
    {Y : TopCat.{0}} (𝒰 : OpenCoverData X) (n : ℕ) (f : Y ⟶ X)
    (hf : ∃ U ∈ 𝒰.sets, Set.range (ConcreteCategory.hom f) ⊆ U)
    (c : singularChainGroup R Y n) :
    (singularChainMap R f n).hom c ∈ smallChainSubmodule R X 𝒰 n := by sorry
