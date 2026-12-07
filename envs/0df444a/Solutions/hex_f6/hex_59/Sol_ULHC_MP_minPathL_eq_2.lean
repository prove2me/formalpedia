-- Prove2me | solution 2 for ULHC.MP.minPathL_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:47:51.652086+00:00
-- url     : https://prove2.me/submissions/51ff5388-cea5-4cef-8036-db8a24ce0ad4

import Mathlib
import Definitions.hex_52.hex_c9.Def_ULHC_MinPath
set_option autoImplicit true
open ULHC ULHC.MP
variable {α : Type}
variable [DecidableEq α]
variable (NL : List α) (src mid tgt : α → Bool) (edge : α → α → Bool) (w : α → ℕ)
theorem solution :
    minPathL NL src mid tgt edge w = (amin (srcF NL src mid tgt edge w) NL).map Prod.snd := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
