-- Prove2me | solution 2 for ULHC.MP.isPath_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:57:23.62149+00:00
-- url     : https://prove2.me/submissions/a75acdd0-1950-4a30-bb3c-13acffb8d73b

import Mathlib
import Definitions.hex_52.hex_c9.Def_ULHC_MinPath
set_option autoImplicit true
open ULHC ULHC.MP
variable {α : Type}
variable {src mid tgt : α → Bool} {edge : α → α → Bool} {w : α → ℕ}
theorem solution {x : α} {L : List α} :
    IsPath src mid tgt edge (x :: L) ↔ src x = true ∧ IsTail mid tgt edge x L := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
