-- Prove2me | Theorems.hex_38.hex_fb.Thm_SphereOddDegree_exists_classifyingHom_ne_one
-- name    : SphereOddDegree.exists_classifyingHom_ne_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:12:49.755284+00:00
-- url     : https://prove2.me/theorems/38fb823a-a7ce-5e36-bd6a-72f6e4bd8a74
-- title:
--   Sphere Odd Degree: exists classifying Hom ne one
-- statement:
--   **Nontriviality of the classifying character.** For `n ≥ 1` and any base
--   point `x : RP n`, some class of `π₁(RP n, x)` has classifying value `≠ 1`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/MonodromyNontrivial.lean#L111-L117
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/MonodromyNontrivial.lean#L111-L117

import Definitions.hex_d5.hex_8a.Def_NRR_OddSphereDegree_DoubleCoverClass
import Mathlib.Analysis.Normed.Module.Connected
import Definitions.hex_83.hex_86.Def_NRR_OddSphereDegree_MonodromyNontrivial
set_option autoImplicit true
noncomputable section
open SphereOddDegree
open CategoryTheory unitInterval

theorem SphereOddDegree.exists_classifyingHom_ne_one (n : ℕ) (hn : 1 ≤ n) (x : RP n) :
    ∃ a : FundamentalGroup (RP n) x, classifyingHom n x a ≠ 1 := by sorry
