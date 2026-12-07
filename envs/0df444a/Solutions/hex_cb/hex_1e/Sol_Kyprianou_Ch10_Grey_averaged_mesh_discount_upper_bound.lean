-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.averaged_mesh_discount_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T17:14:56.597952+00:00
-- url     : https://prove2.me/submissions/422ad18f-f79a-44cb-8b32-29d9274060eb

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Theorems.hex_c0.hex_d5.Thm_Kyprianou_Ch10_Grey_extended_exponential_jensen
import Theorems.hex_e7.hex_bf.Thm_Kyprianou_Ch10_Grey_shifted_mesh_integral_averages_exactly

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.Grey

theorem solution (f : ℝ → Mass) (hf : Measurable f) (q h : ℝ) (hq : 0 ≤ q)
    (hh : 0 < h) (n : ℕ) :
    Immigration.expNegExtended (ENNReal.ofReal q *
      ∫⁻ s in Ioc (0 : ℝ) ((n : ℝ)*h), f s ∂volume) ≤
      ENNReal.ofReal h⁻¹ * ∫⁻ a in Ioc (0 : ℝ) h,
        Immigration.expNegExtended (ENNReal.ofReal (q*h) *
          ∑ i ∈ Finset.range n, f (a+(i : ℝ)*h)) ∂volume := by
  let P := ENNReal.ofReal h⁻¹ • (volume : Measure ℝ).restrict (Ioc 0 h)
  haveI : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp only [P,Measure.smul_apply,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,smul_eq_mul]
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hh.le),inv_mul_cancel₀ hh.ne',ENNReal.ofReal_one]
  let Z := fun a : ℝ => ENNReal.ofReal (q*h) * ∑ i ∈ Finset.range n, f (a+(i : ℝ)*h)
  have hZ : Measurable Z := by
    unfold Z
    exact measurable_const.mul (Finset.measurable_sum _ fun i _ => hf.comp (measurable_id.add_const _))
  have H := extended_exponential_jensen P Z hZ
  have e : (∫⁻ a, Z a ∂P) = ENNReal.ofReal q *
      ∫⁻ s in Ioc (0 : ℝ) ((n : ℝ)*h), f s ∂volume := by
    change (∫⁻ a, Z a ∂(ENNReal.ofReal h⁻¹ • (volume : Measure ℝ).restrict (Ioc 0 h))) = _
    unfold Z
    rw [lintegral_smul_measure,smul_eq_mul,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      shifted_mesh_integral_averages_exactly f hf h hh.le n,← mul_assoc,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hh.le)]
    have he : h⁻¹*(q*h) = q := by field_simp [hh.ne']
    rw [he]
  rw [e] at H
  change _ ≤ ∫⁻ a, Immigration.expNegExtended (Z a) ∂(ENNReal.ofReal h⁻¹ • (volume : Measure ℝ).restrict (Ioc 0 h)) at H
  rw [lintegral_smul_measure,smul_eq_mul] at H
  exact H
