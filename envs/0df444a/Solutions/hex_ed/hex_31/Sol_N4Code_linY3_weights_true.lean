-- Prove2me | solution 1 for N4Code.linY3_weights_true
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:37:11.761852+00:00
-- url     : https://prove2.me/submissions/a1ce4f1a-9e6d-4de0-b261-8166949ca29d

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_b4.hex_d1.Thm_N4Code_linear_dRow0
import Theorems.hex_5d.hex_9e.Thm_N4Code_lin_dRow0_flip_true
import Theorems.hex_f0.hex_fb.Thm_N4Code_lin_dRow1_flip_true
import Theorems.hex_ee.hex_4e.Thm_N4Code_lin_dRow2_flip_true
import Theorems.hex_dc.hex_c2.Thm_N4Code_lin_dRow3_flip_true
import Theorems.hex_ef.hex_ae.Thm_N4Code_linear_w3_pos_of_true

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n3 n5 n6 : ℕ} (y : Word (n3 + n5 + n6))
    (t : Fin (n3 + n5 + n6)) (hcol : linearCode n3 n5 n6 t = col3) (ht : y t = true)
    (he0 : dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y =
      dRow (linearCode n3 n5 n6) ⟨1, by decide⟩ y)
    (he2 : dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y ≤
      dRow (linearCode n3 n5 n6) ⟨2, by decide⟩ y)
    (he3 : dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y ≤
      dRow (linearCode n3 n5 n6) ⟨3, by decide⟩ y) :
    linY3 (linearCode n3 n5 n6) t y := by
  unfold linY3 gY3
  have h0 := lin_dRow0_flip_true y t hcol ht
  have h1 := lin_dRow1_flip_true y t hcol ht
  have h2 := lin_dRow2_flip_true y t hcol ht
  have h3 := lin_dRow3_flip_true y t hcol ht
  have h0' : dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ (flipBit t y) =
      dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y - 1 := by omega
  have h1' : dRow (linearCode n3 n5 n6) ⟨1, by decide⟩ (flipBit t y) =
      dRow (linearCode n3 n5 n6) ⟨1, by decide⟩ y - 1 := by omega
  have h2' : dRow (linearCode n3 n5 n6) ⟨2, by decide⟩ (flipBit t y) =
      dRow (linearCode n3 n5 n6) ⟨2, by decide⟩ y + 1 := h2
  have h3' : dRow (linearCode n3 n5 n6) ⟨3, by decide⟩ (flipBit t y) =
      dRow (linearCode n3 n5 n6) ⟨3, by decide⟩ y + 1 := h3
  have hw3pos : 1 ≤ w_i (linearCode n3 n5 n6) 3 y :=
    linear_w3_pos_of_true y t hcol ht
  have he0pos : 1 ≤ dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y := by
    rw [linear_dRow0]
    omega
  unfold linP linO
  rw [h1', h2', h0', h3']
  constructor
  · rw [← he0]
    have hle1 : dRow (linearCode n3 n5 n6) ⟨0, by omega⟩ y - 1 ≤
        dRow (linearCode n3 n5 n6) ⟨2, by omega⟩ y + 1 := by omega
    have hle2 : dRow (linearCode n3 n5 n6) ⟨0, by omega⟩ y - 1 ≤
        dRow (linearCode n3 n5 n6) ⟨3, by omega⟩ y + 1 := by omega
    rw [min_eq_left hle1, min_eq_left hle2]
  · constructor
    · rw [← he0]
      have hle1 : dRow (linearCode n3 n5 n6) ⟨0, by omega⟩ y - 1 ≤
        dRow (linearCode n3 n5 n6) ⟨2, by omega⟩ y + 1 := by omega
      have hle2 : dRow (linearCode n3 n5 n6) ⟨0, by omega⟩ y ≤
        dRow (linearCode n3 n5 n6) ⟨2, by omega⟩ y := by omega
      rw [min_eq_left hle1]
      rw [min_eq_left hle2]
      omega
    · rw [← he0]
      have hle1 : dRow (linearCode n3 n5 n6) ⟨0, by omega⟩ y ≤
        dRow (linearCode n3 n5 n6) ⟨2, by omega⟩ y := by omega
      have hle2 : dRow (linearCode n3 n5 n6) ⟨0, by omega⟩ y ≤
        dRow (linearCode n3 n5 n6) ⟨3, by omega⟩ y := by omega
      rw [min_eq_left hle1, min_eq_left hle2]
end N4Code
