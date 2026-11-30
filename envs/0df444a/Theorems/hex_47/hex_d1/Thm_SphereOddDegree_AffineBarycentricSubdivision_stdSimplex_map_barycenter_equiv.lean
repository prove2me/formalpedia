-- Prove2me | Theorems.hex_47.hex_d1.Thm_SphereOddDegree_AffineBarycentricSubdivision_stdSimplex_map_barycenter_equiv
-- name    : SphereOddDegree.AffineBarycentricSubdivision.stdSimplex_map_barycenter_equiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:23:25.531539+00:00
-- url     : https://prove2.me/theorems/47d18f37-7441-4a8f-ab27-7c0d8592eb62
-- title:
--   Affine Barycentric Subdivision: std Simplex map barycenter equiv
-- statement:
--   The Affine Barycentric Subdivision construction uses the std Simplex map barycenter equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AffineInternalSwapLemmas.lean#L32-L43
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AffineInternalSwapLemmas.lean#L32-L43

import Definitions.hex_e9.hex_b3.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineBarycentricSubdivision
import Definitions.hex_a7.hex_ef.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineInternalSwapLemmas
set_option autoImplicit true
open scoped BigOperators
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

theorem SphereOddDegree.AffineBarycentricSubdivision.stdSimplex_map_barycenter_equiv (e : X ≃ Y) [Nonempty X] [Nonempty Y] :
    stdSimplex.map (S := ℝ) (X := X) (Y := Y) e
        (stdSimplex.barycenter (X := X) (𝕜 := ℝ))
      = stdSimplex.barycenter (X := Y) (𝕜 := ℝ) := by sorry
