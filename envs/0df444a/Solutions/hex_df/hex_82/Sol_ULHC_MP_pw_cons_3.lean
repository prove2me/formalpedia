-- Prove2me | solution 3 for ULHC.MP.pw_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:55:34.201616+00:00
-- url     : https://prove2.me/submissions/55b5d752-e4fa-492e-9702-9e66dfac8542

import Mathlib
import Definitions.hex_52.hex_c9.Def_ULHC_MinPath
set_option autoImplicit true
open ULHC ULHC.MP
variable {α : Type}
variable {src mid tgt : α → Bool} {edge : α → α → Bool} {w : α → ℕ}
theorem solution (x : α) (L : List α) : pw w (x :: L) = w x + pw w L := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
