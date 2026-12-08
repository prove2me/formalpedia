-- Prove2me | solution 2 for ULHC.MP.pw_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:31:02.788683+00:00
-- url     : https://prove2.me/submissions/0d714843-f3f1-403d-8329-df991bc3ce10

import Mathlib
import Definitions.hex_52.hex_c9.Def_ULHC_MinPath
set_option autoImplicit true
open ULHC ULHC.MP
variable {α : Type}
variable {src mid tgt : α → Bool} {edge : α → α → Bool} {w : α → ℕ}
theorem solution (x : α) (L : List α) : pw w (x :: L) = w x + pw w L := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
