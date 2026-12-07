-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_physical_exponential_compensator_integrable_at_finite_total_occupation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T08:21:20.266118+00:00
-- url     : https://prove2.me/submissions/57accaae-0e08-4562-9b41-3b876731f8fc

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false

theorem solution (Y : Time → Mass) (hY : Measurable Y) (q : Time) (c : ℝ)
    (hInt : (∫⁻ s in Ici (0 : ℝ), Y s.toNNReal ∂volume) ≠ ⊤) :
    IntegrableOn (fun r : ℝ => (Y r.toNNReal).toReal *
        (c * Real.exp (-((q : ℝ)*(Y r.toNNReal).toReal)))) (Ioi 0) volume := by
  let f (r : ℝ) : ℝ := (Y r.toNNReal).toReal *
    (c * Real.exp (-((q : ℝ)*(Y r.toNNReal).toReal)))
  let P := (volume : Measure ℝ).restrict (Ioi 0)
  have hYm : Measurable (fun r : ℝ => Y r.toNNReal) := hY.comp measurable_real_toNNReal
  have hFin : (∫⁻ r, Y r.toNNReal ∂P) ≠ ⊤ :=
    ne_top_of_le_ne_top hInt (lintegral_mono_set Ioi_subset_Ici_self)
  have hyI : Integrable (fun r : ℝ => (Y r.toNNReal).toReal) P :=
    integrable_toReal_of_lintegral_ne_top hYm.aemeasurable hFin
  have hf : Measurable f := by
    exact hYm.ennreal_toReal.mul
      ((Real.continuous_exp.measurable.comp (hYm.ennreal_toReal.const_mul (q : ℝ)).neg).const_mul c)
  have hfI : Integrable f P := by
    apply (hyI.const_mul |c|).mono' hf.aestronglyMeasurable
    apply Eventually.of_forall
    intro r
    let y := Y r.toNNReal
    have hExp : Real.exp (-((q : ℝ)*y.toReal)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg q.coe_nonneg ENNReal.toReal_nonneg))
    change ‖y.toReal * (c * Real.exp (-((q : ℝ)*y.toReal)))‖ ≤ |c| *y.toReal
    simp only [norm_mul,Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg,
      abs_of_nonneg (Real.exp_nonneg _)]
    rw [← mul_assoc,mul_comm y.toReal |c|]
    exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg) hExp
  exact hfI
