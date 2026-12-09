-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.slidingCashPathEnvelope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T02:49:33.880301+00:00
-- url     : https://prove2.me/submissions/20932ada-d8fb-4f41-81ce-1aae8090c561

import Theorems.hex_3d.hex_a9.Thm_Renaud2019_Parisian_Bridges_slidingIntegralBudget
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false

open scoped Classical in
theorem solution (T h : ℝ) (hT : 0 ≤ T) (hh : 0 < h) (hh₁ : h ≤ 1)
    (X D B f : ℝ → ℝ) (hmX : Measurable X) (hmB : Measurable B)
    (hD : Monotone D) (hD₀ : ∀ s ≥ 0, 0 ≤ D s)
    (hmf : Measurable f) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ u v, |f u-f v| ≤ C*|u-v|)
    (hB : ∀ s, ‖B s‖ ≤ 1)
    (S : Set ℝ) (hmS : MeasurableSet S) (x : ℝ) :
    ‖(∫ s in Ioo (0:ℝ) T,
        if s ∈ S then B s*(f (x+X (s+h)-D s)-f (x+X (s+h)-D (s+h))) else 0)/h‖ ≤ C*D (T+1) := by
  let V := (volume : Measure ℝ).restrict (Ioo (0:ℝ) T)
  let A (s : ℝ) := if s ∈ S then B s*(f (x+X (s+h)-D s)-f (x+X (s+h)-D (s+h))) else 0
  have hmD := hD.measurable
  have hmXs := hmX.comp (measurable_id.add_const h)
  have hmDs := hmD.comp (measurable_id.add_const h)
  have hmA : Measurable A := Measurable.ite hmS (hmB.mul
    ((hmf.comp ((measurable_const.add hmXs).sub hmD)).sub
      (hmf.comp ((measurable_const.add hmXs).sub hmDs)))) measurable_const
  have hEn (s : ℝ) : ‖A s‖ ≤ C*(D (s+h)-D s) := by
    have H := hD (le_add_of_nonneg_right hh.le : s ≤ s+h)
    by_cases hs : s ∈ S
    · change ‖(if s ∈ S then B s*(f (x+X (s+h)-D s)-f (x+X (s+h)-D (s+h))) else 0)‖ ≤ _
      rw [if_pos hs,norm_mul,Real.norm_eq_abs]
      calc
        _ ≤ |f (x+X (s+h)-D s)-f (x+X (s+h)-D (s+h))| := by
          simpa only [one_mul,Real.norm_eq_abs] using mul_le_mul_of_nonneg_right (hB s) (abs_nonneg _)
        _ ≤ _ := by
          have H₀ := hf (x+X (s+h)-D s) (x+X (s+h)-D (s+h))
          rw [show x+X (s+h)-D s-(x+X (s+h)-D (s+h)) = D (s+h)-D s by ring,
            abs_of_nonneg (sub_nonneg.mpr H)] at H₀
          exact H₀
    · rw [show A s = 0 from if_neg hs, norm_zero]
      exact mul_nonneg hC (sub_nonneg.mpr H)
  have hDI (a b : ℝ) : IntervalIntegrable D volume a b := by
    rw [intervalIntegrable_iff]
    letI : IsFiniteMeasure ((volume : Measure ℝ).restrict (uIoc a b)) :=
      ⟨by rw [Measure.restrict_apply_univ,Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
    apply Integrable.of_mem_Icc (D (min a b)) (D (max a b)) hmD.aemeasurable
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_uIoc] with s hs
    exact ⟨hD (uIoc_subset_uIcc hs).1,hD (uIoc_subset_uIcc hs).2⟩
  have hshift : IntervalIntegrable (fun s => D (s+h)) volume 0 T := by
    simpa only [sub_self,add_sub_cancel_right] using (hDI h (T+h)).comp_add_right h
  have hI : IntegrableOn (fun s => C*(D (s+h)-D s)) (Ioo (0:ℝ) T) := by
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).1
      ((hshift.sub (hDI 0 T)).const_mul C)).mono_set Ioo_subset_Ioc_self
  have hAi : Integrable A V := by
    apply hI.mono' hmA.aestronglyMeasurable
    exact Eventually.of_forall hEn
  have hd (s : ℝ) (hs : s ∈ Icc 0 (T+h)) : 0 ≤ D s ∧ D s ≤ D (T+1) :=
    ⟨hD₀ s hs.1,hD (by linarith [hs.2])⟩
  have HB := Renaud2019.Parisian.Bridges.slidingIntegralBudget T h (D (T+1)) hT hh.le D hDI hd
  change ‖(∫ s, A s ∂V)/h‖ ≤ _
  rw [Real.norm_eq_abs,abs_div,abs_of_pos hh]
  apply (div_le_iff₀ hh).2
  calc
    _ = ‖∫ s, A s ∂V‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ s, ‖A s‖ ∂V := norm_integral_le_integral_norm _
    _ ≤ ∫ s, C*(D (s+h)-D s) ∂V := integral_mono hAi.norm hI hEn
    _ = C*(∫ s in (0:ℝ)..T, D (s+h)-D s) := by
      rw [MeasureTheory.integral_const_mul,intervalIntegral.integral_of_le hT,integral_Ioc_eq_integral_Ioo]
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left HB hC]
