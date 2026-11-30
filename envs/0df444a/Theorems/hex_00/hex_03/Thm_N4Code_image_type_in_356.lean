-- Prove2me | Theorems.hex_00.hex_03.Thm_N4Code_image_type_in_356
-- name    : N4Code.image_type_in_356
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:03:25.391833+00:00
-- url     : https://prove2.me/theorems/000359d1-eecb-45c1-91ea-670103d2879f
-- title:
--   N4 Code: image type in 356
-- statement:
--   The image of a type-3/5/6 column under the equivalence action is a
--   type-3/5/6 column.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8421-L8450
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8421-L8450

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.image_type_in_356 {n : ℕ} {C C' : Code n} (_hC : IsLinear C) (hC' : IsLinear C')
    {ρ : Equiv (Fin 4) (Fin 4)} {p : Equiv (Fin n) (Fin n)} {f : Fin n → Bool}
    (hh : ∀ t : Fin n, C' (p t) = rowPermute ρ (if f t then flipCol (C t) else C t))
    (t : Fin n) (hi : colVal (C t) = 3 ∨ colVal (C t) = 5 ∨ colVal (C t) = 6) :
    colVal (rowPermute ρ (if f t then flipCol (C t) else C t)) = 3 ∨
      colVal (rowPermute ρ (if f t then flipCol (C t) else C t)) = 5 ∨
      colVal (rowPermute ρ (if f t then flipCol (C t) else C t)) = 6 := by sorry
