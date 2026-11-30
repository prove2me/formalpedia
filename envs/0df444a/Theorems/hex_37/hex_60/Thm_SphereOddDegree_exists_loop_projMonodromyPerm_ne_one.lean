-- Prove2me | Theorems.hex_37.hex_60.Thm_SphereOddDegree_exists_loop_projMonodromyPerm_ne_one
-- name    : SphereOddDegree.exists_loop_projMonodromyPerm_ne_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:12:49.970659+00:00
-- url     : https://prove2.me/theorems/3760825a-c2de-5072-acd4-a71887c34286
-- title:
--   Sphere Odd Degree: exists loop proj Monodromy Perm ne one
-- statement:
--   **A sheet-swapping loop.** For `n ≥ 1` and any base point `x : RP n`, there
--   is a loop class at `x` whose monodromy permutation of the two-element fibre is
--   nontrivial (it swaps the two sheets of the double cover).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/MonodromyNontrivial.lean#L91-L105
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/MonodromyNontrivial.lean#L91-L105

import Definitions.hex_d5.hex_8a.Def_NRR_OddSphereDegree_DoubleCoverClass
import Mathlib.Analysis.Normed.Module.Connected
import Definitions.hex_83.hex_86.Def_NRR_OddSphereDegree_MonodromyNontrivial
set_option autoImplicit true
noncomputable section
open SphereOddDegree
open CategoryTheory unitInterval

theorem SphereOddDegree.exists_loop_projMonodromyPerm_ne_one (n : ℕ) (hn : 1 ≤ n) (x : RP n) :
    ∃ γ : Path.Homotopic.Quotient x x, projMonodromyPerm n γ ≠ 1 := by sorry
