-- Prove2me | Theorems.hex_26.hex_da.Thm_N4Code_flip_unflip_contradiction
-- name    : N4Code.flip_unflip_contradiction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:21:55.378944+00:00
-- url     : https://prove2.me/theorems/26da34db-aa55-4edb-8e98-5dcc75104bb2
-- title:
--   N4 Code: flip unflip contradiction
-- statement:
--   A flipped and an unflipped image of the same column cannot both be linear
--   types (their row-1 bits contradict).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8384-L8401
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8384-L8401

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.flip_unflip_contradiction {ρ : Equiv (Fin 4) (Fin 4)} {c : Column}
    (h1 : colVal (rowPermute ρ c) = 3 ∨ colVal (rowPermute ρ c) = 5 ∨
      colVal (rowPermute ρ c) = 6)
    (h2 : colVal (rowPermute ρ (flipCol c)) = 3 ∨ colVal (rowPermute ρ (flipCol c)) = 5 ∨
      colVal (rowPermute ρ (flipCol c)) = 6) : False := by sorry
