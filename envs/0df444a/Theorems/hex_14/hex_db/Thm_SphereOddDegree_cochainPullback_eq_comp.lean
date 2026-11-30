-- Prove2me | Theorems.hex_14.hex_db.Thm_SphereOddDegree_cochainPullback_eq_comp
-- name    : SphereOddDegree.cochainPullback_eq_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:01:38.14439+00:00
-- url     : https://prove2.me/theorems/14db5301-ab62-57fe-b710-995ab56b9b45
-- title:
--   Sphere Odd Degree: cochain Pullback eq comp
-- statement:
--   The cochain pullback is precomposition with the chain map (definitional).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/KroneckerNaturality.lean#L63-L65
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/KroneckerNaturality.lean#L63-L65

import Definitions.hex_d9.hex_57.Def_NRR_OddSphereDegree_AlgebraicTopology_H1ClassifierZMod2
import Definitions.hex_e4.hex_80.Def_NRR_OddSphereDegree_AlgebraicTopology_KroneckerNaturality
set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits
noncomputable section
open SphereOddDegree
variable {X Y : TopCat.{0}}

theorem SphereOddDegree.cochainPullback_eq_comp (f : X ⟶ Y) (n : ℕ)
    (φ : singularCochainGroup (ZMod 2) Y n) :
    cochainPullback f n φ = (chainMapZMod2 f).f n ≫ φ := by sorry
