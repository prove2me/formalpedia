-- Prove2me | solution 1 for zero_in_open
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:26:41.338843+00:00
-- url     : https://prove2.me/submissions/850e7b2c-0e4e-4799-9887-1327d41eab4a

import Mathlib
import Definitions.hex_fc.hex_ea.Def_OneMfld_ClassifyInterval

set_option autoImplicit true
open Function
open Set
theorem _root_.solution (a b : NNReal) (h : IsOpen ((Ioo a b) ∪ {0})) : a ≤ 0 ∧ 0 < b := by
  by_contra h'
  simp only [nonpos_iff_eq_zero, not_and, not_lt] at h'
  by_cases ha : a = 0
  · specialize h' ha
    rw [ha] at h
    rw [h'] at h
    simp only [lt_self_iff_false, not_false_eq_true, Ioo_eq_empty, union_singleton,
      insert_empty_eq] at h
    have : ¬ IsOpen ({ 0 } : Set NNReal) := not_isOpen_singleton 0
    apply this
    assumption
  · let U := Set.Iio (a / 2)
    have openU : IsOpen U := by exact isOpen_Iio
    let U' := U ∩ (Ioo a b ∪ {0})
    let openU' : IsOpen U' := by exact IsOpen.inter openU h
    have U0 : U' = { 0 } := by
      ext x
      simp only [mem_singleton_iff]
      apply Iff.intro
      · intro hx
        dsimp [U, U'] at hx
        simp only [union_singleton, mem_inter_iff, mem_Iio, mem_insert_iff, mem_Ioo] at hx
        have hx1 := hx.1
        have hx2 := hx.2
        rcases hx2 with (hx2|hx2)
        · exact hx2
        · have : a < x := hx2.1
          exfalso
          have this' : a < a / 2 := by exact gt_trans hx1 this
          have this'' : a.toReal < a.toReal / 2 := by exact this'
          have this3 : 0 ≤ a.toReal := by exact NNReal.zero_le_coe
          linarith
      · intro hx
        dsimp [U, U']
        simp only [union_singleton, mem_inter_iff, mem_Iio, mem_insert_iff, mem_Ioo]
        apply And.intro
        · rw [hx]
          have : 0 < a := by exact pos_iff_ne_zero.mpr ha
          exact half_pos this
        · left ; assumption
    have : ¬ IsOpen ({ 0 } : Set NNReal) := not_isOpen_singleton 0
    apply this
    rwa [U0] at openU'
