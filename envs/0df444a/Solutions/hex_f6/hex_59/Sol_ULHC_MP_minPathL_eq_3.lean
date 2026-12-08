-- Prove2me | solution 3 for ULHC.MP.minPathL_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:31:18.757141+00:00
-- url     : https://prove2.me/submissions/8ee8cbe2-d9f2-41ec-876a-c1b956ee1f4d

import Mathlib
import Definitions.hex_52.hex_c9.Def_ULHC_MinPath
set_option autoImplicit true
open ULHC ULHC.MP
variable {α : Type}
variable [DecidableEq α]
variable (NL : List α) (src mid tgt : α → Bool) (edge : α → α → Bool) (w : α → ℕ)
theorem solution :
    minPathL NL src mid tgt edge w = (amin (srcF NL src mid tgt edge w) NL).map Prod.snd := by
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
  | (try unfold minPathL; try unfold src; try unfold mid; first | rfl | ring | abel | norm_num | simp_all | grind)
