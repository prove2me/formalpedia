-- Prove2me | Theorems.hex_31.hex_d6.Thm_SphereOddDegree_kroneckerMap_naturality_apply
-- name    : SphereOddDegree.kroneckerMap_naturality_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:57:08.175787+00:00
-- url     : https://prove2.me/theorems/31d6e053-8730-5187-9d87-c41f4469fd98
-- title:
--   Sphere Odd Degree: kronecker Map naturality apply
-- statement:
--   Element form of `kroneckerMap_naturality`: `⟨f^* a, z⟩ = ⟨a, f_* z⟩`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/KroneckerNaturality.lean#L106-L115
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/KroneckerNaturality.lean#L106-L115

import Definitions.hex_d9.hex_57.Def_NRR_OddSphereDegree_AlgebraicTopology_H1ClassifierZMod2
import Definitions.hex_e4.hex_80.Def_NRR_OddSphereDegree_AlgebraicTopology_KroneckerNaturality
set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits
noncomputable section
open SphereOddDegree
variable {X Y : TopCat.{0}}

theorem SphereOddDegree.kroneckerMap_naturality_apply (f : X ⟶ Y) (n : ℕ) (a : cohomologyZMod2 Y n) :
    (kroneckerMap X n).hom ((cohPullback f n).hom a)
      = ((kroneckerMap Y n).hom a).comp (homologyPushZMod2 f n).hom := by sorry
