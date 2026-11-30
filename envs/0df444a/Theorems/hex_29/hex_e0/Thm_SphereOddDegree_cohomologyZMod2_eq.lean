-- Prove2me | Theorems.hex_29.hex_e0.Thm_SphereOddDegree_cohomologyZMod2_eq
-- name    : SphereOddDegree.cohomologyZMod2_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:13:15.780123+00:00
-- url     : https://prove2.me/theorems/29e03037-b16c-4aed-b2d3-9bbd889c9186
-- title:
--   Sphere Odd Degree: cohomology ZMod2 eq
-- statement:
--   `cohomologyZMod2` is the constructed singular cohomology object.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CohomologyCupProduct.lean#L54-L55
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CohomologyCupProduct.lean#L54-L55

import Definitions.hex_49.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_CochainCupLeibniz
import Mathlib.Algebra.Homology.ConcreteCategory
import Definitions.hex_ac.hex_2d.Def_NRR_OddSphereDegree_AlgebraicTopology_CohomologyCupProduct
set_option autoImplicit true
open CategoryTheory Limits AlgebraicTopology SphereOddDegree.AlexanderWhitney
open SphereOddDegree
noncomputable section

theorem SphereOddDegree.cohomologyZMod2_eq (X : TopCat.{0}) (n : ℕ) :
    cohomologyZMod2 X n = (singularCohomologyZMod2 n).obj (Opposite.op X) := by sorry
