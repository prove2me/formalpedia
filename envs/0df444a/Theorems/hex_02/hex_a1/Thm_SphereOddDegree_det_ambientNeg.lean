-- Prove2me | Theorems.hex_02.hex_a1.Thm_SphereOddDegree_det_ambientNeg
-- name    : SphereOddDegree.det_ambientNeg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:40:35.987031+00:00
-- url     : https://prove2.me/theorems/02a1cb74-8e4e-4259-8932-cb153c1f74a7
-- title:
--   Sphere Odd Degree: det ambient Neg
-- statement:
--   The determinant of the ambient antipodal linear map `x ↦ -x` on `ℝ^(n+1)`
--   is `(-1)^(n+1)`.
--
--   This is the ambient orientation calculation used by the later theorem
--   `degree (antipodal n) = (-1)^(n+1)`: the antipodal map is the restriction to the
--   sphere of this linear map, and its determinant gives the expected degree sign.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/Degree.lean#L46-L52
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/Degree.lean#L46-L52

import Definitions.hex_cb.hex_9a.Def_NRR_OddSphereDegree_TopCatBridge
import Definitions.hex_e2.hex_9f.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyFunctorAPI
import Definitions.hex_fe.hex_3a.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvariance
import Mathlib.LinearAlgebra.Determinant
import Definitions.hex_7e.hex_d2.Def_NRR_OddSphereDegree_AlgebraicTopology_Degree
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree

theorem SphereOddDegree.det_ambientNeg (n : ℕ) :
    LinearMap.det
        (-LinearMap.id :
          EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
      = (-1) ^ (n + 1) := by sorry
