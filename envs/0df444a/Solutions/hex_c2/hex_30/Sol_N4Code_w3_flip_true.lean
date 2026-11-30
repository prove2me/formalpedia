-- Prove2me | solution 1 for N4Code.w3_flip_true
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:02:11.574801+00:00
-- url     : https://prove2.me/submissions/82199807-7895-4401-a75d-81bccfb4ddff

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_43.hex_41.Thm_N4Code_colVal_col3
import Theorems.hex_7f.hex_1b.Thm_N4Code_w_i_eq_card_onesOn


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (y : Word n)
    (hcol : C t = col3) (ht : y t = true) :
    w_i C 3 (flipBit t y) + 1 = w_i C 3 y := by
  rw [w_i_eq_card_onesOn, w_i_eq_card_onesOn]
  unfold onesOn
  have hset : (fiber C 3).filter (fun u : Fin n => flipBit t y u = true) =
      ((fiber C 3).filter (fun u : Fin n => y u = true)).erase t := by
    ext u
    by_cases hut : u = t
    · subst u
      simp [fiber, hcol, colVal_col3, ht, flipBit]
    · simp [hut, flipBit]
  have hmem : t ∈ (fiber C 3).filter (fun u : Fin n => y u = true) := by
    simp [fiber, hcol, colVal_col3, ht]
  rw [hset, Finset.card_erase_of_mem hmem]
  have hpos : 0 < ((fiber C 3).filter (fun u : Fin n => y u = true)).card :=
    Finset.card_pos.mpr ⟨t, hmem⟩
  omega
end N4Code
