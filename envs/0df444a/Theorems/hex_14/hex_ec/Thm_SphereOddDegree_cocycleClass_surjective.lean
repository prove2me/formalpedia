-- Prove2me | Theorems.hex_14.hex_ec.Thm_SphereOddDegree_cocycleClass_surjective
-- name    : SphereOddDegree.cocycleClass_surjective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:31:28.713471+00:00
-- url     : https://prove2.me/theorems/14ecf01e-811d-50d1-84b9-38b0ef91cc9c
-- title:
--   Sphere Odd Degree: cocycle Class surjective
-- statement:
--   Every cohomology class is the class of a cocycle.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CohomologyCupProduct.lean#L91-L100
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CohomologyCupProduct.lean#L91-L100

import Definitions.hex_49.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_CochainCupLeibniz
import Mathlib.Algebra.Homology.ConcreteCategory
import Definitions.hex_ac.hex_2d.Def_NRR_OddSphereDegree_AlgebraicTopology_CohomologyCupProduct
set_option autoImplicit true
open CategoryTheory Limits AlgebraicTopology SphereOddDegree.AlexanderWhitney
open SphereOddDegree
noncomputable section

theorem SphereOddDegree.cocycleClass_surjective (X : TopCat.{0}) (n : ℕ) (a : cohomologyZMod2 X n) :
    ∃ (φ : singularCochainGroup (ZMod 2) X n) (hφ : cochainCoboundary (ZMod 2) X n φ = 0),
      cocycleClass X n φ hφ = a := by sorry
