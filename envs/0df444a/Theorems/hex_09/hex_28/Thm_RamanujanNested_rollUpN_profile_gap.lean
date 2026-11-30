-- Prove2me | Theorems.hex_09.hex_28.Thm_RamanujanNested_rollUpN_profile_gap
-- name    : RamanujanNested.rollUpN_profile_gap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T06:54:34.370866+00:00
-- url     : https://prove2.me/theorems/0928ccf3-acf0-4198-b2fe-6f8770dc9c6e
-- title:
--   Ramanujan Nested: roll Up N profile gap
-- statement:
--   **Explicit gap bound for a profile.**
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/ProfileGap.lean#L38-L159
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/ProfileGap.lean#L38-L159

module
public import Mathlib
public import Definitions.hex_f6.hex_4d.Def_RamanujanNested_NthRootChain
public import Definitions.hex_a9.hex_ff.Def_RamanujanNested_ProfileGap
set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Finset Filter Topology

theorem RamanujanNested.rollUpN_profile_gap {n : ℕ} (hn : 1 ≤ n) :
    ∀ (d : ℕ) (a R : ℕ → ℝ), (∀ k, 1 ≤ R (k + 1)) →
      (∀ k, R (k + 1) ^ n = 1 + a (k + 1) * R (k + 2)) →
      1 ≤ rollUpN n a 1 d ∧ 0 ≤ R 1 - rollUpN n a 1 d ∧
        R 1 - rollUpN n a 1 d ≤ R 1 * ∏ j ∈ range d, (1 - 1 / R (j + 1)) := by sorry
