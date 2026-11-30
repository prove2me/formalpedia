-- Prove2me | Theorems.hex_23.hex_cd.Thm_SphereOddDegree_AffineBarycentricSubdivision_iteratedSubdivisionHomotopy_preserves_smallChains
-- name    : SphereOddDegree.AffineBarycentricSubdivision.iteratedSubdivisionHomotopy_preserves_smallChains
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:12:39.385162+00:00
-- url     : https://prove2.me/theorems/23cd558c-2500-54dd-9776-3b93088cd002
-- title:
--   Affine Barycentric Subdivision: iterated Subdivision Homotopy preserves small Chains
-- statement:
--   The Affine Barycentric Subdivision construction uses the iterated Subdivision Homotopy preserves small Chains property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/IteratedSubdivisionHomotopySmall.lean#L136-L143
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/IteratedSubdivisionHomotopySmall.lean#L136-L143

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

theorem SphereOddDegree.AffineBarycentricSubdivision.iteratedSubdivisionHomotopy_preserves_smallChains (R : Type) [CommRing R]
    (𝒰 : OpenCoverData X) (N n : ℕ) :
    ∀ c ∈ smallChainSubmodule R X 𝒰 n,
      barycentricSubdivisionIterHomotopyLinearMap R X N n c
        ∈ smallChainSubmodule R X 𝒰 (n + 1) := by sorry
