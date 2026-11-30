-- Prove2me | Theorems.hex_31.hex_02.Thm_SphereOddDegree_cupHomologyRight_apply
-- name    : SphereOddDegree.cupHomologyRight_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:40:43.226203+00:00
-- url     : https://prove2.me/theorems/31028210-7683-5278-8b33-9de07067a78f
-- title:
--   Sphere Odd Degree: cup Homology Right apply
-- statement:
--   `cupHomologyRight` on the class of `ψ` is the class of `φ ⌣ ψ`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CohomologyCupProduct.lean#L442-L452
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CohomologyCupProduct.lean#L442-L452

import Definitions.hex_49.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_CochainCupLeibniz
import Mathlib.Algebra.Homology.ConcreteCategory
import Definitions.hex_ac.hex_2d.Def_NRR_OddSphereDegree_AlgebraicTopology_CohomologyCupProduct
import Theorems.hex_ac.hex_65.Thm_SphereOddDegree_cochainCupZMod2_respects_cocycles

set_option autoImplicit true
open CategoryTheory Limits AlgebraicTopology SphereOddDegree.AlexanderWhitney
open SphereOddDegree
noncomputable section

theorem SphereOddDegree.cupHomologyRight_apply (X : TopCat.{0}) (p q : ℕ)
    (φ : singularCochainGroup (ZMod 2) X p) (hφ : cochainCoboundary (ZMod 2) X p φ = 0)
    (ψ : singularCochainGroup (ZMod 2) X q) (hψ : cochainCoboundary (ZMod 2) X q ψ = 0) :
    (cupHomologyRight X p q φ hφ).hom (cocycleClass X q ψ hψ)
      = cocycleClass X (p + q) (cochainCup p q φ ψ)
          (cochainCupZMod2_respects_cocycles p q φ ψ hφ hψ) := by sorry
