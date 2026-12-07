-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.shifted_mesh_integral_averages_exactly
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T15:50:02.580487+00:00
-- url     : https://prove2.me/submissions/f76807ec-deff-49f0-b279-394c3d5d138b

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Order.Interval.Set.LinearOrder

set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal

theorem solution (f : ℝ → ℝ≥0∞) (hf : Measurable f) (h : ℝ) (hh : 0 ≤ h) (n : ℕ) :
    (∫⁻ a in Ioc (0 : ℝ) h, (∑ i ∈ Finset.range n, f (a+(i : ℝ)*h)) ∂volume) =
      ∫⁻ s in Ioc (0 : ℝ) ((n : ℝ)*h), f s ∂volume := by
  have hShift (b : ℝ) :
      (∫⁻ a in Ioc (0 : ℝ) h, f (a+b) ∂volume) =
        ∫⁻ s in Ioc b (b+h), f s ∂volume := by
    let g := fun a : ℝ => a+b
    have hm : Measurable g := measurable_id.add_const _
    have he : g ⁻¹' Ioc b (b+h) = Ioc 0 h := by
      ext a
      change (b < a+b ∧ a+b ≤ b+h) ↔ (0 < a ∧ a ≤ h)
      constructor <;> intro H <;> exact ⟨by linarith [H.1],by linarith [H.2]⟩
    have hM : ((volume : Measure ℝ).restrict (Ioc 0 h)).map g =
        (volume : Measure ℝ).restrict (Ioc b (b+h)) := by
      rw [← he,← Measure.restrict_map hm measurableSet_Ioc]
      rw [show (volume : Measure ℝ).map g = volume from map_add_right_eq_self volume b]
    rw [← lintegral_map hf hm,hM]
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ,Nat.cast_succ,add_mul,one_mul]
    have hm : Measurable (fun a : ℝ => f (a+(n : ℝ)*h)) := hf.comp (measurable_id.add_const _)
    rw [lintegral_add_right _ hm,ih,hShift]
    have ha : 0 ≤ (n : ℝ)*h := mul_nonneg (Nat.cast_nonneg n) hh
    rw [← lintegral_union measurableSet_Ioc (disjoint_left.mpr fun _ hx hy => (not_lt_of_ge hx.2) hy.1),
      Ioc_union_Ioc_eq_Ioc ha (le_add_of_nonneg_right hh)]
