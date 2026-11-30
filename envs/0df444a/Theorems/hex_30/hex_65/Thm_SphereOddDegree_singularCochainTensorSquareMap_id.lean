-- Prove2me | Theorems.hex_30.hex_65.Thm_SphereOddDegree_singularCochainTensorSquareMap_id
-- name    : SphereOddDegree.singularCochainTensorSquareMap_id
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:40:55.472838+00:00
-- url     : https://prove2.me/theorems/30652f40-e71d-4ff5-9af5-32ff7f99cacc
-- title:
--   Sphere Odd Degree: singular Cochain Tensor Square Map id
-- statement:
--   Functoriality: the cochain tensor-square pullback preserves identities.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProductScaffolding.lean#L112-L116
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProductScaffolding.lean#L112-L116

import Definitions.hex_8a.hex_23.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomology
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Definitions.hex_22.hex_52.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductScaffolding
set_option autoImplicit true
open CategoryTheory MonoidalCategory Limits
open SphereOddDegree

theorem SphereOddDegree.singularCochainTensorSquareMap_id (R : Type) [CommRing R]
    (M : ModuleCat.{0} R) (X : TopCat.{0}ᵒᵖ) :
    singularCochainTensorSquareMap R M (𝟙 X) = 𝟙 _ := by sorry
