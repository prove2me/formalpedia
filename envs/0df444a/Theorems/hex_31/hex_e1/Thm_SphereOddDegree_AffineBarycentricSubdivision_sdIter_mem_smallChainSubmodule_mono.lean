-- Prove2me | Theorems.hex_31.hex_e1.Thm_SphereOddDegree_AffineBarycentricSubdivision_sdIter_mem_smallChainSubmodule_mono
-- name    : SphereOddDegree.AffineBarycentricSubdivision.sdIter_mem_smallChainSubmodule_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:16:17.555921+00:00
-- url     : https://prove2.me/theorems/31e1c06c-08a1-4e83-8249-e3a0bb2b0632
-- title:
--   Affine Barycentric Subdivision: sd Iter mem small Chain Submodule mono
-- statement:
--   **Monotonicity in the number of subdivisions.** If `sd^N c` is a small chain
--   and `N ≤ M`, then `sd^M c` is a small chain.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/IteratedSubdivisionSmallChains.lean#L76-L82
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/IteratedSubdivisionSmallChains.lean#L76-L82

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

theorem SphereOddDegree.AffineBarycentricSubdivision.sdIter_mem_smallChainSubmodule_mono (R : Type) [CommRing R]
    (𝒰 : OpenCoverData X) {N M n : ℕ} (hNM : N ≤ M) {c : singularChainGroup R X n}
    (hc : barycentricSubdivisionIterLinearMap R X N n c ∈ smallChainSubmodule R X 𝒰 n) :
    barycentricSubdivisionIterLinearMap R X M n c ∈ smallChainSubmodule R X 𝒰 n := by sorry
