-- Prove2me | Theorems.hex_08.hex_8a.Thm_SphereOddDegree_AffineBarycentricSubdivision_internal_faces_sum_eq_zero
-- name    : SphereOddDegree.AffineBarycentricSubdivision.internal_faces_sum_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:38:49.156146+00:00
-- url     : https://prove2.me/theorems/088af6ff-8b5a-5f7e-969b-d181cec6a1d4
-- title:
--   Affine Barycentric Subdivision: internal faces sum eq zero
-- statement:
--   The internal-face double sum vanishes by adjacent-swap involution
--   cancellation.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricBoundaryCancellation.lean#L292-L308
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricBoundaryCancellation.lean#L292-L308

import Definitions.hex_4f.hex_46.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionOperator
import Definitions.hex_76.hex_92.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineInternalSwapFace
import Definitions.hex_9f.hex_72.Def_NRR_OddSphereDegree_AlgebraicTopology_PermSignAdjacentSwap
import Definitions.hex_ac.hex_88.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineLastFaceIdentity
import Definitions.hex_b1.hex_e0.Def_NRR_OddSphereDegree_AlgebraicTopology_PermSignLastFaceFinished
import Definitions.hex_8a.hex_3e.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricFiniteCancellation
import Mathlib
import Definitions.hex_46.hex_1a.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricBoundaryCancellation
set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision

theorem SphereOddDegree.AffineBarycentricSubdivision.internal_faces_sum_eq_zero (R : Type) [CommRing R] (X : TopCat.{0}) (n : ℕ)
    (σ : singularSimplices X (n + 1)) :
    (∑ π : Equiv.Perm (Fin (n + 2)),
        ∑ i : Fin (n + 1),
          permSignCoeff R π •
            ((-1 : R) ^ (Fin.castSucc i).val •
              chainGenerator R X n
                (AlexanderWhitney.faceSimplex X n (Fin.castSucc i)
                  (barycentricSubdivSimplex X (n + 1) π σ)))) = 0 := by sorry
