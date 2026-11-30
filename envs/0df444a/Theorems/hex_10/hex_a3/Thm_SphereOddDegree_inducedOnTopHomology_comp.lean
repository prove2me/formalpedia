-- Prove2me | Theorems.hex_10.hex_a3.Thm_SphereOddDegree_inducedOnTopHomology_comp
-- name    : SphereOddDegree.inducedOnTopHomology_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:42:29.154328+00:00
-- url     : https://prove2.me/theorems/10a38363-dd72-51da-bf9e-e95cce6fac92
-- title:
--   Sphere Odd Degree: induced On Top Homology comp
-- statement:
--   Functoriality of the induced endomorphism, in categorical composition form.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/Degree.lean#L95-L98
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/Degree.lean#L95-L98

import Definitions.hex_cb.hex_9a.Def_NRR_OddSphereDegree_TopCatBridge
import Definitions.hex_e2.hex_9f.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyFunctorAPI
import Definitions.hex_fe.hex_3a.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvariance
import Mathlib.LinearAlgebra.Determinant
import Definitions.hex_7e.hex_d2.Def_NRR_OddSphereDegree_AlgebraicTopology_Degree
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree

theorem SphereOddDegree.inducedOnTopHomology_comp {n : ℕ} (f g : C(Sphere n, Sphere n)) :
    inducedOnTopHomology (g.comp f)
      = inducedOnTopHomology f ≫ inducedOnTopHomology g := by sorry
