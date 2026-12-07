-- Prove2me | solution 1 for SignOpNorm.lemma2_reduction_to_h
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-07T15:23:19.080035+00:00
-- url     : https://prove2.me/submissions/caf50ecc-ded4-4400-ad4e-14f4e7006e22

import Definitions.hex_5d.hex_b7.Def_SignOpNorm_Basic
open SignOpNorm

open SignOpNorm in
theorem solution (f : ℝ → ℝ) (hf : ContinuousOn f I) :
    ContinuousOn (hfun f) (Set.Icc 0 1) ∧ hfun f 0 = 0 ∧
    J f = (∫ x in (0 : ℝ)..1, f x) - (∫ x in (-1 : ℝ)..0, f x) ∧
    J f = ∫ x in (0 : ℝ)..1, hfun f x := by
  have hI0 : Set.Icc (0:ℝ) 1 ⊆ I := Set.Icc_subset_Icc (by norm_num) le_rfl
  have hI1 : Set.Icc (-1:ℝ) 0 ⊆ I := Set.Icc_subset_Icc le_rfl (by norm_num)
  have hc0 : ContinuousOn f (Set.Icc 0 1) := hf.mono hI0
  have hc1' : ContinuousOn f (Set.Icc (-1) 0) := hf.mono hI1
  have hc1 : ContinuousOn (fun x => -f x) (Set.Icc (-1) 0) := hc1'.neg
  have hi0 : IntervalIntegrable f MeasureTheory.volume 0 1 :=
    hc0.intervalIntegrable_of_Icc (by norm_num)
  have hi1 : IntervalIntegrable (fun x => -f x) MeasureTheory.volume (-1) 0 :=
    hc1.intervalIntegrable_of_Icc (by norm_num)
  have e0 : ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.uIoc (0:ℝ) 1 → Real.sign x * f x = f x := by
    refine Filter.Eventually.of_forall fun x hx => ?_
    rw [Set.uIoc_of_le (by norm_num)] at hx
    rw [Real.sign_of_pos hx.1, one_mul]
  have e1 : ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.uIoc (-1:ℝ) 0 → Real.sign x * f x = -f x := by
    filter_upwards [MeasureTheory.volume.ae_ne (0:ℝ)] with x hx0 hx
    rw [Set.uIoc_of_le (by norm_num)] at hx
    rw [Real.sign_of_neg (lt_of_le_of_ne hx.2 hx0), neg_one_mul]
  have hi0' : IntervalIntegrable (fun x => Real.sign x * f x) MeasureTheory.volume 0 1 :=
    hi0.congr_ae (by
      rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [e0] with x hx h; exact (hx h).symm)
  have hi1' : IntervalIntegrable (fun x => Real.sign x * f x) MeasureTheory.volume (-1) 0 :=
    hi1.congr_ae (by
      rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [e1] with x hx h; exact (hx h).symm)
  have hsplit : J f = (∫ x in (-1:ℝ)..0, -f x) + ∫ x in (0:ℝ)..1, f x := by
    unfold J
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1' hi0',
      intervalIntegral.integral_congr_ae e1, intervalIntegral.integral_congr_ae e0]
  have h3 : J f = (∫ x in (0 : ℝ)..1, f x) - (∫ x in (-1 : ℝ)..0, f x) := by
    rw [hsplit, intervalIntegral.integral_neg]; ring
  have hneg : ContinuousOn (fun x => f (-x)) (Set.Icc 0 1) := by
    refine hc1'.comp continuousOn_neg ?_
    intro x hx; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  refine ⟨hc0.sub hneg, by simp [hfun], h3, ?_⟩
  have hin : IntervalIntegrable (fun x => f (-x)) MeasureTheory.volume 0 1 :=
    hneg.intervalIntegrable_of_Icc (by norm_num)
  unfold hfun
  rw [intervalIntegral.integral_sub hi0 hin, intervalIntegral.integral_comp_neg
    (f := f), h3]
  norm_num
