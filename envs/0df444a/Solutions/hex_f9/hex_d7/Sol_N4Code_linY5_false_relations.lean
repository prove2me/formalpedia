-- Prove2me | solution 1 for N4Code.linY5_false_relations
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:37:05.390169+00:00
-- url     : https://prove2.me/submissions/f5009b67-0415-4078-a62e-d75f55811531

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_55.hex_2f.Thm_N4Code_lin_dRow0_flip_false
import Theorems.hex_e1.hex_6f.Thm_N4Code_lin_dRow1_flip_false
import Theorems.hex_fc.hex_d6.Thm_N4Code_lin_dRow2_flip_false
import Theorems.hex_3c.hex_68.Thm_N4Code_lin_dRow3_flip_false

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n3 n5 n6 : ℕ} (y : Word (n3 + n5 + n6))
    (t : Fin (n3 + n5 + n6)) (hcol : linearCode n3 n5 n6 t = col3) (ht : y t = false)
    (hy : linY5 (linearCode n3 n5 n6) t y) :
    dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y + 1 =
        dRow (linearCode n3 n5 n6) ⟨2, by decide⟩ y ∧
      dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y + 1 ≤
        dRow (linearCode n3 n5 n6) ⟨1, by decide⟩ y ∧
      dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y + 2 ≤
        dRow (linearCode n3 n5 n6) ⟨3, by decide⟩ y := by
  let L := linearCode n3 n5 n6
  unfold linY5 gY5 at hy
  rcases hy with ⟨h1, h2, h3⟩
  change linP L (flipBit t y) = linO L y at h1
  change linO L (flipBit t y) = linP L y at h2
  change linO L y < linO L (flipBit t y) at h3
  have h0 := lin_dRow0_flip_false y t hcol ht
  have h1f := lin_dRow1_flip_false y t hcol ht
  have h2f := lin_dRow2_flip_false y t hcol ht
  have h3f := lin_dRow3_flip_false y t hcol ht
  have h0' : dRow L ⟨0, by decide⟩ (flipBit t y) = dRow L ⟨0, by decide⟩ y + 1 := h0
  have h1' : dRow L ⟨1, by decide⟩ (flipBit t y) = dRow L ⟨1, by decide⟩ y + 1 := h1f
  have h2' : dRow L ⟨2, by decide⟩ (flipBit t y) = dRow L ⟨2, by decide⟩ y - 1 := by
    change dRow (linearCode n3 n5 n6) ⟨2, by decide⟩ (flipBit t y) =
      dRow (linearCode n3 n5 n6) ⟨2, by decide⟩ y - 1
    omega
  have h3' : dRow L ⟨3, by decide⟩ (flipBit t y) = dRow L ⟨3, by decide⟩ y - 1 := by
    change dRow (linearCode n3 n5 n6) ⟨3, by decide⟩ (flipBit t y) =
      dRow (linearCode n3 n5 n6) ⟨3, by decide⟩ y - 1
    omega
  have hPp : linP L (flipBit t y) =
      min (dRow L ⟨1, by decide⟩ y + 1) (dRow L ⟨2, by decide⟩ y - 1) := by
    unfold linP
    rw [h1', h2']
  have hOp : linO L (flipBit t y) =
      min (dRow L ⟨0, by decide⟩ y + 1) (dRow L ⟨3, by decide⟩ y - 1) := by
    unfold linO
    rw [h0', h3']
  have hP : linP L y = min (dRow L ⟨1, by decide⟩ y) (dRow L ⟨2, by decide⟩ y) := rfl
  have hO : linO L y = min (dRow L ⟨0, by decide⟩ y) (dRow L ⟨3, by decide⟩ y) := rfl
  have he0le : dRow L ⟨0, by decide⟩ y ≤ dRow L ⟨3, by decide⟩ y := by
    by_contra hn
    have h30 : dRow L ⟨3, by decide⟩ y < dRow L ⟨0, by decide⟩ y := by omega
    have hm1 : min (dRow L ⟨0, by decide⟩ y) (dRow L ⟨3, by decide⟩ y) =
        dRow L ⟨3, by decide⟩ y := min_eq_right (le_of_lt h30)
    have hm2 : dRow L ⟨0, by decide⟩ y ≤
        min (dRow L ⟨0, by decide⟩ y + 1) (dRow L ⟨3, by decide⟩ y - 1) := by
      apply le_min
      · omega
      · omega
    rw [hO, hOp] at h3
    rw [hm1] at h3
    omega
  have h3lt : dRow L ⟨0, by decide⟩ y < dRow L ⟨3, by decide⟩ y - 1 := by
    have h3v : linO L y < linO L (flipBit t y) := h3
    rw [hO, hOp] at h3v
    have hle3 : min (dRow L ⟨0, by decide⟩ y + 1) (dRow L ⟨3, by decide⟩ y - 1) ≤
        dRow L ⟨3, by decide⟩ y - 1 := Nat.min_le_right _ _
    have hminO' : min (dRow L ⟨0, by decide⟩ y) (dRow L ⟨3, by decide⟩ y) =
        dRow L ⟨0, by decide⟩ y := min_eq_left he0le
    rw [hminO'] at h3v
    exact lt_of_lt_of_le h3v hle3
  have h3lt' : dRow L ⟨0, by decide⟩ y + 1 < dRow L ⟨3, by decide⟩ y := by
    have hle : dRow L ⟨0, by decide⟩ y + 1 ≤ dRow L ⟨3, by decide⟩ y - 1 :=
      Nat.succ_le_of_lt h3lt
    have hbpos3 : 0 < dRow L ⟨3, by decide⟩ y := by
      by_contra hb
      have hb0 : dRow L ⟨3, by decide⟩ y = 0 := by omega
      have hle0 : dRow L ⟨0, by decide⟩ y + 1 ≤ (0 : ℕ) := by
        rw [hb0] at hle
        omega
      omega
    exact lt_of_le_of_lt hle (Nat.sub_lt hbpos3 (by decide : 0 < 1))
  have he3ge : dRow L ⟨0, by decide⟩ y + 1 ≤ dRow L ⟨3, by decide⟩ y - 1 :=
    Nat.succ_le_of_lt h3lt
  have hmin3 : min (dRow L ⟨0, by decide⟩ y + 1) (dRow L ⟨3, by decide⟩ y - 1) =
      dRow L ⟨0, by decide⟩ y + 1 := by
    rw [min_eq_left he3ge]
  have h2' : dRow L ⟨0, by decide⟩ y + 1 =
      min (dRow L ⟨1, by decide⟩ y) (dRow L ⟨2, by decide⟩ y) := by
    rw [hOp, hP] at h2
    rwa [hmin3] at h2
  have he1ge : dRow L ⟨0, by decide⟩ y + 1 ≤ dRow L ⟨1, by decide⟩ y :=
    (le_min_iff.mp (le_of_eq h2')).1
  have he2ge : dRow L ⟨0, by decide⟩ y + 1 ≤ dRow L ⟨2, by decide⟩ y :=
    (le_min_iff.mp (le_of_eq h2')).2
  have hminO : min (dRow L ⟨0, by decide⟩ y) (dRow L ⟨3, by decide⟩ y) =
      dRow L ⟨0, by decide⟩ y := min_eq_left he0le
  have h1' : min (dRow L ⟨1, by decide⟩ y + 1) (dRow L ⟨2, by decide⟩ y - 1) =
      dRow L ⟨0, by decide⟩ y := by
    rw [hPp, hO] at h1
    rwa [hminO] at h1
  have hcase : dRow L ⟨1, by decide⟩ y + 1 = dRow L ⟨0, by decide⟩ y ∨
      dRow L ⟨2, by decide⟩ y - 1 = dRow L ⟨0, by decide⟩ y := by
    by_cases hle : dRow L ⟨1, by decide⟩ y + 1 ≤ dRow L ⟨2, by decide⟩ y - 1
    · left
      rw [min_eq_left hle] at h1'
      omega
    · right
      rw [min_eq_right (le_of_not_ge hle)] at h1'
      omega
  constructor
  · change dRow L ⟨0, by decide⟩ y + 1 = dRow L ⟨2, by decide⟩ y
    rcases hcase with hc | hc
    · omega
    · omega
  · constructor
    · exact he1ge
    · exact Nat.succ_le_of_lt h3lt'
end N4Code
