-- Prove2me | Theorems.hex_00.hex_b2.Thm_SphereOddDegree_projMonodromyEquiv_apply
-- name    : SphereOddDegree.projMonodromyEquiv_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:54:33.106235+00:00
-- url     : https://prove2.me/theorems/00b2024d-86c1-5aa0-af53-ebe9be388bef
-- title:
--   Sphere Odd Degree: proj Monodromy Equiv apply
-- statement:
--   The equivalence `projMonodromyEquiv` acts as the underlying monodromy map.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Monodromy.lean#L226-L228
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Monodromy.lean#L226-L228

import Definitions.hex_18.hex_a7.Def_NRR_OddSphereDegree_Covering
import Mathlib.Topology.Homotopy.Lifting
import Definitions.hex_b9.hex_17.Def_NRR_OddSphereDegree_Monodromy
set_option autoImplicit true
noncomputable section
open SphereOddDegree
open CategoryTheory unitInterval

theorem SphereOddDegree.projMonodromyEquiv_apply (n : ℕ) {x y : RP n}
    (γ : Path.Homotopic.Quotient x y) (e : proj n ⁻¹' {x}) :
    projMonodromyEquiv n γ e = projMonodromy n γ e := by sorry

attribute [defeq] SphereOddDegree.projMonodromyEquiv_apply
