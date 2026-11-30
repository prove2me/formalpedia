-- Prove2me | Theorems.hex_04.hex_bf.Thm_SphereOddDegree_AffineBarycentricSubdivision_faceSimplex_last_eq_subdiv_faceData
-- name    : SphereOddDegree.AffineBarycentricSubdivision.faceSimplex_last_eq_subdiv_faceData
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:33:30.017173+00:00
-- url     : https://prove2.me/theorems/04bf077f-97f9-553c-bae6-76119e0499d6
-- title:
--   Affine Barycentric Subdivision: face Simplex last eq subdiv face Data
-- statement:
--   **Last-face identity at the chain level, face-data form.** If `j = π (last)`
--   and, on the remaining vertices, `π` is `j.succAbove ∘ ρ`, then the last boundary
--   face of the `π`-subdivision summand is the `ρ`-subdivision summand of the `j`-th
--   boundary face of `σ`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricBoundaryCancellation.lean#L206-L230
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricBoundaryCancellation.lean#L206-L230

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

theorem SphereOddDegree.AffineBarycentricSubdivision.faceSimplex_last_eq_subdiv_faceData (X : TopCat.{0}) (n : ℕ)
    (π : Equiv.Perm (Fin (n + 2))) (j : Fin (n + 2)) (ρ : Equiv.Perm (Fin (n + 1)))
    (hρ : ∀ t : Fin (n + 1), j.succAbove (ρ t) = π (Fin.castSucc t))
    (σ : singularSimplices X (n + 1)) :
    AlexanderWhitney.faceSimplex X n (lastVertex n)
        (barycentricSubdivSimplex X (n + 1) π σ)
      = barycentricSubdivSimplex X n ρ (AlexanderWhitney.faceSimplex X n j σ) := by sorry
