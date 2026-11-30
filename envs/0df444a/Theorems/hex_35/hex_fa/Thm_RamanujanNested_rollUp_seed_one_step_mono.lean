-- Prove2me | Theorems.hex_35.hex_fa.Thm_RamanujanNested_rollUp_seed_one_step_mono
-- name    : RamanujanNested.rollUp_seed_one_step_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T06:55:32.708454+00:00
-- url     : https://prove2.me/theorems/35fada1c-cdf8-45b8-bcd9-b40e03ad5e09
-- title:
--   Ramanujan Nested: roll Up seed one step mono
-- statement:
--   Single-step monotonicity: adding one more layer (with the canonical seed
--   `1`) never decreases the truncated radical, provided every coefficient is
--   nonnegative. Stated with `a` quantified inside the induction (same reason as
--   in `Bounds.lean`: the inductive step needs the claim for the *shifted*
--   coefficient sequence, not just the original `a`).
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/Monotone.lean#L22-L45
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/Monotone.lean#L22-L45

module
public import Definitions.hex_20.hex_47.Def_RamanujanNested_Defs
public import Definitions.hex_5f.hex_11.Def_RamanujanNested_Monotone
set_option autoImplicit true
@[expose] public section
open RamanujanNested

theorem RamanujanNested.rollUp_seed_one_step_mono :
    ∀ (N : ℕ) (a : ℕ → ℝ), (∀ k, 0 ≤ a k) → rollUp a 1 N ≤ rollUp a 1 (N + 1) := by sorry
