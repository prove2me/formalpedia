-- Prove2me | Theorems.hex_47.hex_ca.Thm_SphereOddDegree_AffineBarycentricSubdivision_subdivisionHomotopy_preserves_smallChains
-- name    : SphereOddDegree.AffineBarycentricSubdivision.subdivisionHomotopy_preserves_smallChains
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:17:34.505194+00:00
-- url     : https://prove2.me/theorems/47ca281d-7b57-52d7-98bd-a9e36fc5ae68
-- title:
--   Affine Barycentric Subdivision: subdivision Homotopy preserves small Chains
-- statement:
--   The Affine Barycentric Subdivision construction uses the subdivision Homotopy preserves small Chains property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/IteratedSubdivisionHomotopySmall.lean#L113-L127
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/IteratedSubdivisionHomotopySmall.lean#L113-L127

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

theorem SphereOddDegree.AffineBarycentricSubdivision.subdivisionHomotopy_preserves_smallChains (R : Type) [CommRing R]
    (𝒰 : OpenCoverData X) (n : ℕ) :
    ∀ c ∈ smallChainSubmodule R X 𝒰 n,
      (barycentricSubdivisionHomotopyLinearMap R X n).hom c
        ∈ smallChainSubmodule R X 𝒰 (n + 1) := by sorry
