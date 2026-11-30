-- Prove2me | Theorems.hex_15.hex_7a.Thm_SphereOddDegree_projMonodromyMulAction_smul
-- name    : SphereOddDegree.projMonodromyMulAction_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:59:04.444527+00:00
-- url     : https://prove2.me/theorems/157a6d80-0ac9-5f39-8b9b-277f37984e32
-- title:
--   Sphere Odd Degree: proj Monodromy Mul Action smul
-- statement:
--   The `projMonodromyMulAction` scalar action is the monodromy permutation of
--   the underlying loop applied to the fibre point.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Monodromy.lean#L309-L312
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Monodromy.lean#L309-L312

import Definitions.hex_18.hex_a7.Def_NRR_OddSphereDegree_Covering
import Mathlib.Topology.Homotopy.Lifting
import Definitions.hex_b9.hex_17.Def_NRR_OddSphereDegree_Monodromy
set_option autoImplicit true
noncomputable section
open SphereOddDegree
open CategoryTheory unitInterval

theorem SphereOddDegree.projMonodromyMulAction_smul (n : ℕ) (x : RP n)
    (a : FundamentalGroup (RP n) x) (e : proj n ⁻¹' {x}) :
    (projMonodromyMulAction n x).toSMul.smul a e
      = projMonodromyPerm n (FundamentalGroup.toPath a) e := by sorry
