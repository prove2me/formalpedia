-- Prove2me | solution 1 for relu_ioo
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:25:49.084852+00:00
-- url     : https://prove2.me/submissions/49556fab-8642-482c-8801-c771d94ab637

import Mathlib
import Definitions.hex_fc.hex_ea.Def_OneMfld_ClassifyInterval
import Theorems.hex_17.hex_81.Thm_relu_zero
import Theorems.hex_ac.hex_79.Thm_proj_relu
import Theorems.hex_3f.hex_08.Thm_P2M_proj_relu__663cbd470f6b
import Theorems.hex_5c.hex_1e.Thm_relu_proj

set_option autoImplicit true
open Function
open Set
theorem _root_.solution (a b : Real) :
  (relu '' (Set.Ioo a b) = Set.Ioo (relu a) (relu b)) ∨
  (relu '' (Set.Ioo a b) = Set.Ico 0 (relu b)) ∨
  (relu '' (Set.Ioo a b) = { 0 }) ∨
  (relu '' (Set.Ioo a b) = ∅) := by
  by_cases ha : a > 0
  · by_cases hb : b > 0
    · left
      ext z
      simp only [mem_image, mem_Ioo]
      constructor
      · intro ⟨ x, ⟨ hx, hxz ⟩ ⟩
        have hax : relu a < relu x := by
          apply NNReal.coe_lt_coe.mp
          rw [proj_relu]
          rw [proj_relu]
          exact hx.1
          linarith
          linarith
        have hxb : relu x < relu b := by
          apply NNReal.coe_lt_coe.mp
          rw [proj_relu]
          rw [proj_relu]
          exact hx.2
          linarith
          linarith
        rw [hxz] at hax
        rw [hxz] at hxb
        exact ⟨hax, hxb⟩
      · intro ⟨ haz, hzb ⟩
        use z
        rw [relu_proj]
        simp only [and_true]
        have haz' : NNReal.toReal (relu a) < NNReal.toReal z := by exact haz
        have hzb' : NNReal.toReal z < NNReal.toReal (relu b) := by exact hzb
        rw [proj_relu] at hzb'
        rw [proj_relu] at haz'
        exact ⟨haz', hzb'⟩
        exact ha
        exact hb
    · have : Ioo a b = ∅ := by
        ext z
        simp only [mem_Ioo, mem_empty_iff_false, iff_false, not_and, not_lt]
        intro ha
        linarith
      rw [this]
      simp only [image_empty]
      simp only [or_true]
  · by_cases hb : b > 0
    · by_cases ha0 : a = 0
      · rw [ha0]
        left
        ext z
        simp only [mem_image, mem_Ioo]
        apply Iff.intro
        · intro ⟨ y, ⟨ h0y, hyb ⟩, hyz ⟩
          rw [←hyz]
          apply And.intro
          · rw [relu_zero]
            have : 0 < NNReal.toReal (relu y) := by
              rw [proj_relu]
              assumption
              linarith
            simp only [gt_iff_lt]
            exact this
          · have : NNReal.toReal (relu y) < NNReal.toReal (relu b) := by
              rw [proj_relu]
              rw [proj_relu]
              assumption
              linarith
              linarith
            exact this
        · intro ⟨ h0z, hzb ⟩
          use z.toReal
          apply And.intro
          · apply And.intro
            · simp only [NNReal.coe_pos]
              exact pos_of_gt h0z
            · have : NNReal.toReal z < NNReal.toReal (relu b) := by exact hzb
              exact Real.lt_toNNReal_iff_coe_lt.mp hzb
          · exact relu_proj
      · right ; left
        ext z
        simp only [mem_image, mem_Ioo, mem_Ico, zero_le, true_and]
        apply Iff.intro
        · intro ⟨ y, ⟨ hay, hyb ⟩ , hyz ⟩
          rw [←hyz]
          dsimp [relu]
          simp only [gt_iff_lt]
          refine NNReal.coe_lt_coe.mp ?_
          simp only [NNReal.coe_mk, lt_sup_iff, sup_lt_iff, lt_self_iff_false, and_false, or_false]
          apply And.intro <;> linarith
        · intro hzb
          use NNReal.toReal z
          apply And.intro
          · apply And.intro
            · have ha0' : a < 0 := by
                simp only [gt_iff_lt, not_lt] at ha
                exact lt_of_le_of_ne ha ha0
              have h0z : 0 ≤ (relu z) := by exact zero_le
              have h0z' : a < relu z := by exact lt_of_le_of_lt' h0z ha0'
              rw [relu_proj] at h0z'
              assumption
            · have : NNReal.toReal z < NNReal.toReal (relu b) := by exact hzb
              rw [proj_relu] at this
              assumption
              assumption
          · rw [relu_proj]
    · by_cases hab : a ≥ b
      · have : Ioo a b = ∅ := by
          exact Ioo_eq_empty_of_le hab
        rw [this]
        simp only [image_empty, or_true]
      · right ; right ; left
        ext z
        simp only [mem_image, mem_Ioo, mem_singleton_iff]
        constructor
        · rintro ⟨ y, hy, hyz ⟩
          have : y ≤ 0 := by linarith
          have h' := proj_relu' this
          rw [hyz] at h'
          exact NNReal.coe_eq_zero.mp h'
        · intro hz
          have hab' : a < b := by linarith
          use (a + b) / 2
          apply And.intro
          · apply And.intro
            · exact left_lt_add_div_two.mpr hab'
            · exact add_div_two_lt_right.mpr hab'
          · have hn : (a + b) / 2 ≤ 0 := by linarith
            rw [hz]
            apply NNReal.coe_eq_zero.mp
            exact proj_relu' hn
