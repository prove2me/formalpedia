-- Prove2me | solution 1 for N4Code.linY3_weights_false
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:48:25.296124+00:00
-- url     : https://prove2.me/submissions/a89472ab-2fe6-4a62-8332-19ed329842bc

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_67.hex_38.Thm_N4Code_linear_dRow2
import Theorems.hex_55.hex_2f.Thm_N4Code_lin_dRow0_flip_false
import Theorems.hex_e1.hex_6f.Thm_N4Code_lin_dRow1_flip_false
import Theorems.hex_a9.hex_0f.Thm_N4Code_linear_w3_lt_n3_of_false
import Theorems.hex_fc.hex_d6.Thm_N4Code_lin_dRow2_flip_false
import Theorems.hex_3c.hex_68.Thm_N4Code_lin_dRow3_flip_false

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n3 n5 n6 : ℕ} (y : Word (n3 + n5 + n6))
    (t : Fin (n3 + n5 + n6)) (hcol : linearCode n3 n5 n6 t = col3) (ht : y t = false)
    (he2 : dRow (linearCode n3 n5 n6) ⟨2, by decide⟩ y =
      dRow (linearCode n3 n5 n6) ⟨3, by decide⟩ y)
    (he0 : dRow (linearCode n3 n5 n6) ⟨2, by decide⟩ y ≤
      dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y)
    (he1 : dRow (linearCode n3 n5 n6) ⟨2, by decide⟩ y ≤
      dRow (linearCode n3 n5 n6) ⟨1, by decide⟩ y) :
    linY3 (linearCode n3 n5 n6) t y := by
  unfold linY3 gY3
  have h0 := lin_dRow0_flip_false y t hcol ht
  have h1 := lin_dRow1_flip_false y t hcol ht
  have h2 := lin_dRow2_flip_false y t hcol ht
  have h3 := lin_dRow3_flip_false y t hcol ht
  have h0' : dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ (flipBit t y) =
      dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y + 1 := h0
  have h1' : dRow (linearCode n3 n5 n6) ⟨1, by decide⟩ (flipBit t y) =
      dRow (linearCode n3 n5 n6) ⟨1, by decide⟩ y + 1 := h1
  have h2' : dRow (linearCode n3 n5 n6) ⟨2, by decide⟩ (flipBit t y) =
      dRow (linearCode n3 n5 n6) ⟨2, by decide⟩ y - 1 := by omega
  have h3' : dRow (linearCode n3 n5 n6) ⟨3, by decide⟩ (flipBit t y) =
      dRow (linearCode n3 n5 n6) ⟨3, by decide⟩ y - 1 := by omega
  have hw3lt : w_i (linearCode n3 n5 n6) 3 y < n3 :=
    linear_w3_lt_n3_of_false y t hcol ht
  have he2pos : 1 ≤ dRow (linearCode n3 n5 n6) ⟨2, by decide⟩ y := by
    rw [linear_dRow2]
    omega
  unfold linP linO
  rw [h1', h2', h0', h3']
  constructor
  · rw [← he2]
    have hle1 : dRow (linearCode n3 n5 n6) ⟨2, by omega⟩ y - 1 ≤
        dRow (linearCode n3 n5 n6) ⟨0, by omega⟩ y + 1 := by omega
    have hle2 : dRow (linearCode n3 n5 n6) ⟨2, by omega⟩ y - 1 ≤
        dRow (linearCode n3 n5 n6) ⟨1, by omega⟩ y + 1 := by omega
    rw [min_eq_right hle1, min_eq_right hle2]
  · constructor
    · have hle1 : dRow (linearCode n3 n5 n6) ⟨2, by omega⟩ y - 1 ≤
        dRow (linearCode n3 n5 n6) ⟨1, by omega⟩ y + 1 := by omega
      have hle2 : dRow (linearCode n3 n5 n6) ⟨2, by omega⟩ y ≤
        dRow (linearCode n3 n5 n6) ⟨1, by omega⟩ y := by omega
      rw [min_eq_right hle1]
      rw [min_eq_right hle2]
      omega
    · rw [← he2]
      have hle1 : dRow (linearCode n3 n5 n6) ⟨2, by omega⟩ y ≤
        dRow (linearCode n3 n5 n6) ⟨0, by omega⟩ y := by omega
      have hle2 : dRow (linearCode n3 n5 n6) ⟨2, by omega⟩ y ≤
        dRow (linearCode n3 n5 n6) ⟨1, by omega⟩ y := by omega
      rw [min_eq_right hle1, min_eq_right hle2]
end N4Code
