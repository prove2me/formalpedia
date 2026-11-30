-- Prove2me | Theorems.hex_31.hex_91.Thm_SphereOddDegree_AffineBarycentricSubdivision_exists_iteratedSubdivision_homotopy_mem_smallChains
-- name    : SphereOddDegree.AffineBarycentricSubdivision.exists_iteratedSubdivision_homotopy_mem_smallChains
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:28:16.385845+00:00
-- url     : https://prove2.me/theorems/3191cde4-ec2b-504f-adc9-ea08277563e3
-- title:
--   Affine Barycentric Subdivision: exists iterated Subdivision homotopy mem small Chains
-- statement:
--   **Subdivision-and-homotopy smallness.** For every chain `c` there is `N` with
--   `sd^N(c)` small and the homotopy term of the (now small) subdivided chain,
--   `H^(N)(sd^N c)`, small.
--
--   (The homotopy term is taken of the *small* subdivided chain `sd^N c`; this is the
--   form that is actually small. See the faithfulness note in the module docstring.)
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/IteratedSubdivisionHomotopySmall.lean#L155-L164
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/IteratedSubdivisionHomotopySmall.lean#L155-L164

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

theorem SphereOddDegree.AffineBarycentricSubdivision.exists_iteratedSubdivision_homotopy_mem_smallChains
    (𝒰 : OpenCoverData X) (R : Type) [CommRing R] (n : ℕ)
    (c : singularChainGroup R X n) :
    ∃ N : ℕ,
      barycentricSubdivisionIterLinearMap R X N n c ∈ smallChainSubmodule R X 𝒰 n
      ∧ barycentricSubdivisionIterHomotopyLinearMap R X N n
          (barycentricSubdivisionIterLinearMap R X N n c)
        ∈ smallChainSubmodule R X 𝒰 (n + 1) := by sorry
