-- Prove2me | Theorems.hex_39.hex_75.Thm_SphereOddDegree_kroneckerMap_naturality
-- name    : SphereOddDegree.kroneckerMap_naturality
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:57:50.449197+00:00
-- url     : https://prove2.me/theorems/39751298-6274-58b5-bd10-e77ea9355ebd
-- title:
--   Sphere Odd Degree: kronecker Map naturality
-- statement:
--   The Sphere Odd Degree construction uses the kronecker Map naturality property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/KroneckerNaturality.lean#L77-L103
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/KroneckerNaturality.lean#L77-L103

import Definitions.hex_d9.hex_57.Def_NRR_OddSphereDegree_AlgebraicTopology_H1ClassifierZMod2
import Definitions.hex_e4.hex_80.Def_NRR_OddSphereDegree_AlgebraicTopology_KroneckerNaturality
set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits
noncomputable section
open SphereOddDegree
variable {X Y : TopCat.{0}}

theorem SphereOddDegree.kroneckerMap_naturality (f : X ⟶ Y) (n : ℕ) :
    cohPullback f n ≫ kroneckerMap X n = kroneckerMap Y n ≫ homologyDualMap f n := by sorry
