-- Prove2me | Theorems.hex_35.hex_2b.Thm_Komlos_sum_tent_sq
-- name    : Komlos.sum_tent_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:19:08.035881+00:00
-- url     : https://prove2.me/theorems/352b3ac9-7caa-4c81-baee-3d2b8a07f344
-- title:
--   Komlos: sum tent sq
-- statement:
--   The sum of the squared tent values is `M * (2 * M ^ 2 + 1) / 3`.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Tent.lean#L89-L98
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Tent.lean#L89-L98

module
public import Mathlib
public import Definitions.hex_64.hex_7b.Def_Komlos_Tent
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset

theorem Komlos.sum_tent_sq (M : ℕ) :
    (∑ j ∈ Icc (-(M : ℤ)) M, tent M j ^ 2) * 3 = (M : ℝ) * (2 * (M : ℝ) ^ 2 + 1) := by sorry
