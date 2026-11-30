-- Prove2me | Theorems.hex_48.hex_96.Thm_Komlos_sum_tent_sub_sq_le_nat
-- name    : Komlos.sum_tent_sub_sq_le_nat
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:20:25.381889+00:00
-- url     : https://prove2.me/theorems/48968cea-44b3-4d97-bcc0-5b0947663e7e
-- title:
--   Komlos: sum tent sub sq le nat
-- statement:
--   The squared `L²` distance between the tent and its translate by `k : ℕ` is at most
--   `2 * M * k ^ 2`.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Tent.lean#L130-L143
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Tent.lean#L130-L143

module
public import Mathlib
public import Definitions.hex_64.hex_7b.Def_Komlos_Tent
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset

theorem Komlos.sum_tent_sub_sq_le_nat (M k : ℕ) (s : Finset ℤ) :
    ∑ j ∈ s, (tent M j - tent M (j - k)) ^ 2 ≤ 2 * M * (k : ℝ) ^ 2 := by sorry
