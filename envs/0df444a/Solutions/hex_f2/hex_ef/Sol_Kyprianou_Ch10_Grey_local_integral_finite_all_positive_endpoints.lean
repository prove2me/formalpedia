-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.local_integral_finite_all_positive_endpoints
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T13:48:14.481674+00:00
-- url     : https://prove2.me/submissions/7de3e022-00fb-42bb-ac9b-3cb80772fb5e

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology Interval

theorem solution (f : ℝ → ℝ) (hC : ContinuousOn f (Ioi (0 : ℝ)))
    (hN : ∀ v : ℝ, 0 < v → 0 ≤ f v) (q : ℝ) (hq : 0 < q) :
    ((∫⁻ s in Ioc (0 : ℝ) q, ENNReal.ofReal (f s) ∂volume) < ⊤) ↔
      ∃ a : ℝ, 0 < a ∧ (∫⁻ s in Ioc (0 : ℝ) a, ENNReal.ofReal (f s) ∂volume) < ⊤ := by
  refine ⟨fun H => ⟨q,hq,H⟩,?_⟩
  rintro ⟨a,ha,hA⟩
  by_cases h : q ≤ a
  · exact (lintegral_mono' (Measure.restrict_mono (Ioc_subset_Ioc_right h) le_rfl) le_rfl).trans_lt hA
  have haq : a ≤ q := le_of_not_ge h
  have hAC (x : ℝ) (hx : x ∈ uIcc a q) : x ∈ Ioi (0 : ℝ) := by
    rw [uIcc_of_le haq] at hx
    exact ha.trans_le hx.1
  have hI : IntegrableOn f (Ioc a q) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le haq).mp ((hC.mono hAC).intervalIntegrable)
  have hF : (∫⁻ s in Ioc a q, ENNReal.ofReal (f s) ∂volume) < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hI]
    · exact ENNReal.ofReal_lt_top
    · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc a q) measurableSet_Ioc] with x hx
      exact hN x (ha.trans hx.1)
  rw [← Ioc_union_Ioc_eq_Ioc ha.le haq,lintegral_union measurableSet_Ioc]
  · exact ENNReal.add_lt_top.mpr ⟨hA,hF⟩
  · refine disjoint_left.mpr fun x hx hy => ?_
    exact (not_lt_of_ge hx.2) hy.1
