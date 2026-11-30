-- Prove2me | Theorems.hex_02.hex_d6.Thm_SphereOddDegree_toTopCatSphereSelfMap_hom_homotopic
-- name    : SphereOddDegree.toTopCatSphereSelfMap_hom_homotopic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:43:15.991899+00:00
-- url     : https://prove2.me/theorems/02d679d8-a0fd-5956-9d3b-1c47bcc205fc
-- title:
--   Sphere Odd Degree: to Top Cat Sphere Self Map hom homotopic
-- statement:
--   The model transport of a self-map of `Sphere n` is conjugate, on underlying
--   spaces, to the original continuous map: homotopic self-maps `f, g` transport to
--   `TopCat.sphere n` self-morphisms whose underlying continuous maps are homotopic.
--
--   This is `ContinuousMap.Homotopic.comp` applied to the conjugation by the bridge
--   isomorphism `topCatSphereIso`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/Degree.lean#L222-L233
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/Degree.lean#L222-L233

import Definitions.hex_cb.hex_9a.Def_NRR_OddSphereDegree_TopCatBridge
import Definitions.hex_e2.hex_9f.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyFunctorAPI
import Definitions.hex_fe.hex_3a.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvariance
import Mathlib.LinearAlgebra.Determinant
import Definitions.hex_7e.hex_d2.Def_NRR_OddSphereDegree_AlgebraicTopology_Degree
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree

theorem SphereOddDegree.toTopCatSphereSelfMap_hom_homotopic {n : ℕ} {f g : C(Sphere n, Sphere n)}
    (h : ContinuousMap.Homotopic f g) :
    ContinuousMap.Homotopic (toTopCatSphereSelfMap f).hom (toTopCatSphereSelfMap g).hom := by sorry
