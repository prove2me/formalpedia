-- Prove2me | solution 3 for ULHC.MP.pw_nil
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:43:49.380501+00:00
-- url     : https://prove2.me/submissions/9bc7b368-8da5-4a47-b522-183e52a7699d

import Mathlib
import Definitions.hex_52.hex_c9.Def_ULHC_MinPath
set_option autoImplicit true
open ULHC ULHC.MP
variable {α : Type}
variable {src mid tgt : α → Bool} {edge : α → α → Bool} {w : α → ℕ}
theorem solution : pw w [] = 0 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
