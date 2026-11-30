-- Prove2me | Theorems.hex_06.hex_e5.Thm_Komlos_sum_tent_sub_sq_le
-- name    : Komlos.sum_tent_sub_sq_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:20:03.82628+00:00
-- url     : https://prove2.me/theorems/06e54dbb-70db-5f87-8c1f-d6e048ee71ad
-- title:
--   Komlos: sum tent sub sq le
-- statement:
--   The squared `L²` distance between the tent and its translate by `m : ℤ` is at most
--   `2 * M * m ^ 2`.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Tent.lean#L147-L155
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Tent.lean#L147-L155

module
public import Mathlib
public import Definitions.hex_64.hex_7b.Def_Komlos_Tent
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset

theorem Komlos.sum_tent_sub_sq_le (M : ℕ) (m : ℤ) (s : Finset ℤ) :
    ∑ j ∈ s, (tent M j - tent M (j - m)) ^ 2 ≤ 2 * M * (m : ℝ) ^ 2 := by sorry
