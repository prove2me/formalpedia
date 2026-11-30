-- Prove2me | Theorems.hex_19.hex_dc.Thm_SphereOddDegree_AffineBarycentricSubdivision_exists_iteratedSubdivision_chain_mem_smallChains
-- name    : SphereOddDegree.AffineBarycentricSubdivision.exists_iteratedSubdivision_chain_mem_smallChains
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:12:19.35669+00:00
-- url     : https://prove2.me/theorems/19dc803b-d374-5a74-9ee6-1d941e741bca
-- title:
--   Affine Barycentric Subdivision: exists iterated Subdivision chain mem small Chains
-- statement:
--   **Main theorem.** For every singular chain `c` and every open cover `𝒰`,
--   some iterated barycentric subdivision `sdᴺ(c)` lies in the submodule of
--   `𝒰`-small chains.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/IteratedSubdivisionSmallChains.lean#L104-L130
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/IteratedSubdivisionSmallChains.lean#L104-L130

import Definitions.hex_bc.hex_81.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallSimplex
import Mathlib
import Definitions.hex_f4.hex_dd.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallChains
set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Limits
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
variable {X : TopCat.{0}}
set_option linter.deprecated false

theorem SphereOddDegree.AffineBarycentricSubdivision.exists_iteratedSubdivision_chain_mem_smallChains
    (𝒰 : OpenCoverData X) (R : Type) [CommRing R] (n : ℕ) (c : singularChainGroup R X n) :
    ∃ N : ℕ,
      barycentricSubdivisionIterLinearMap R X N n c ∈ smallChainSubmodule R X 𝒰 n := by sorry
