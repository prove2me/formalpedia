-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.integrableOfHalfTailBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T20:46:29.071779+00:00
-- url     : https://prove2.me/submissions/025485de-9537-45d4-a90b-bba132c3488a


import Mathlib.MeasureTheory.Integral.Layercake
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    (Y Z : Omega → Real) (hY : AEMeasurable Y P)
    (hy : 0 ≤ᵐ[P] Y) (hz : 0 ≤ᵐ[P] Z) (hZ : Integrable Z P)
    (h : ∀ t : Real, 0 < t →
      P {w | t < Y w} * (1/2 : ENNReal) ≤ P {w | t < Z w}) :
    Integrable Y P := by
  refine ⟨hY.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal hy, lintegral_eq_lintegral_meas_lt P hy hY]
  have hZm : (∫⁻ t in Ioi (0 : Real), P {w | t < Z w}) < ⊤ := by
    rw [← lintegral_eq_lintegral_meas_lt P hz hZ.aemeasurable]
    exact (hasFiniteIntegral_iff_ofReal hz).1 hZ.hasFiniteIntegral
  have hle : (∫⁻ t in Ioi (0 : Real), P {w | t < Y w}) ≤
      ∫⁻ t in Ioi (0 : Real), 2 * P {w | t < Z w} := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have h1 := h t ht
    calc
      P {w | t < Y w} = 2 * (P {w | t < Y w} * (1/2 : ENNReal)) := by
        rw [mul_left_comm, div_eq_mul_inv, one_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
      _ ≤ 2 * P {w | t < Z w} := by gcongr
  rw [lintegral_const_mul' _ _ (by norm_num)] at hle
  exact hle.trans_lt (ENNReal.mul_lt_top (by norm_num) hZm)
