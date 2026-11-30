-- Prove2me | Theorems.hex_3e.hex_2b.Thm_SphereOddDegree_inducedOnTopHomology_comp_mul
-- name    : SphereOddDegree.inducedOnTopHomology_comp_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:42:53.426195+00:00
-- url     : https://prove2.me/theorems/3e2b1701-431f-445f-a973-03bb510bba61
-- title:
--   Sphere Odd Degree: induced On Top Homology comp mul
-- statement:
--   Functoriality of the induced endomorphism, in `End`-monoid product form.
--   Note that in `End X` the product `a * b` is `b ≫ a`, so the order reverses.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/Degree.lean#L102-L105
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/Degree.lean#L102-L105

import Definitions.hex_cb.hex_9a.Def_NRR_OddSphereDegree_TopCatBridge
import Definitions.hex_e2.hex_9f.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyFunctorAPI
import Definitions.hex_fe.hex_3a.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvariance
import Mathlib.LinearAlgebra.Determinant
import Definitions.hex_7e.hex_d2.Def_NRR_OddSphereDegree_AlgebraicTopology_Degree
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree

theorem SphereOddDegree.inducedOnTopHomology_comp_mul {n : ℕ} (f g : C(Sphere n, Sphere n)) :
    inducedOnTopHomology (g.comp f)
      = inducedOnTopHomology g * inducedOnTopHomology f := by sorry
