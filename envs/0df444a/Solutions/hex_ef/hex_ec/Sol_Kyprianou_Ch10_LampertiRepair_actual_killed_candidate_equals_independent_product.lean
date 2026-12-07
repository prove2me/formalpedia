-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_killed_candidate_equals_independent_product
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T15:24:52.943489+00:00
-- url     : https://prove2.me/submissions/9dd058d0-1419-4c63-89e5-26757eac4562

import Mathlib.Tactic.Ring
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Theorems.hex_08.hex_d6.Thm_Kyprianou_Ch10_LampertiRepair_equal_real_negative_laplace_transforms_agree_on_negative_complex_half_plane
import Theorems.hex_f1.hex_74.Thm_Kyprianou_Ch10_LampertiRepair_one_vertical_line_of_exponential_transform_determines_real_measure
import Theorems.hex_9c.hex_3f.Thm_Kyprianou_Ch10_LampertiRepair_actual_killed_increment_kernel
import Theorems.hex_e2.hex_90.Thm_Kyprianou_Ch10_LampertiRepair_negative_laplace_determines_real_measure

open MeasureTheory ProbabilityTheory Set Filter Function Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω ξ η : Type} [MeasurableSpace Ω] [MeasurableSpace ξ] [MeasurableSpace η]
    (X : Levy.PositiveJumpPaths Ω) (ζ : Ω → Mass) (hζ : Measurable ζ)
    (T : Mechanism.Parameters) (hExp : HasKilledLaplaceExponent X ζ T)
    (Z : Levy.PositiveJumpPaths ξ)
    (Q : Measure η) (κ : η → Mass) (hK : Killing.HasExponentialKilling Q κ T.killing)
    (d : Time)
    (hRaw : ∀ q : Time,
      (∫⁻ w, ENNReal.ofReal (Real.exp (-((q : ℝ) * Z.path d w))) ∂Z.law 0) =
        ENNReal.ofReal (Real.exp ((d : ℝ) * (Mechanism.psi T q + (T.killing : ℝ))))) :
    Measure.map (X.path d) ((X.law 0).restrict {w | (d : Mass) < ζ w}) =
      Q {z | (d : Mass) < κ z} • Measure.map (Z.path d) (Z.law 0) := by
  let μ := Measure.map (X.path d) ((X.law 0).restrict {w | (d : Mass) < ζ w})
  let ν := Q {z | (d : Mass) < κ z} • Measure.map (Z.path d) (Z.law 0)
  obtain ⟨_,hμ⟩ := Kyprianou.Ch10.LampertiRepair.actual_killed_increment_kernel X ζ hζ T hExp d
  have hm (r : ℝ) : Measurable (fun x : ℝ => Real.exp (-r*x)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)
  have he (r : ℝ) (hr : 0 < r) : (∫⁻ x, ENNReal.ofReal (Real.exp (-r*x)) ∂ν) =
      ENNReal.ofReal (Real.exp ((d : ℝ) * Mechanism.psi T (Real.toNNReal r))) := by
    let f (z : ℝ) := ENNReal.ofReal (Real.exp (-r*z))
    have hF : Measurable f := ENNReal.measurable_ofReal.comp (hm r)
    have hR := hRaw (Real.toNNReal r)
    have hq : (Real.toNNReal r : ℝ) = r := Real.coe_toNNReal _ hr.le
    rw [hq] at hR
    change (∫⁻ x,f x ∂ν) = _
    rw [show ν = _ from rfl,lintegral_smul_measure,lintegral_map hF (Z.coordinate_measurable d)]
    change Q {z | (d : Mass) < κ z} * (∫⁻ w, ENNReal.ofReal (Real.exp (-r * Z.path d w)) ∂Z.law 0) = _
    simp only [neg_mul]
    rw [hR,hK d,← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
    congr 2
    ring
  have heμ (r : ℝ) (hr : 0 < r) : (∫⁻ x, ENNReal.ofReal (Real.exp (-r*x)) ∂μ) =
      ENNReal.ofReal (Real.exp ((d : ℝ) * Mechanism.psi T (Real.toNNReal r))) := by
    have H := (hμ (Real.toNNReal r)).2
    rw [Real.coe_toNNReal _ hr.le] at H
    simpa only [neg_mul] using H
  refine Kyprianou.Ch10.LampertiRepair.negative_laplace_determines_real_measure μ ν ?_ ?_ ?_
  · intro r hr
    have H := (hμ (Real.toNNReal r)).1
    rw [Real.coe_toNNReal _ hr.le] at H
    simpa only [neg_mul] using H
  · intro r hr
    exact (lintegral_ofReal_ne_top_iff_integrable (hm r).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => Real.exp_nonneg _)).mp (he r hr ▸ ENNReal.ofReal_ne_top)
  · intro r hr
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => Real.exp_nonneg _)
      (hm r).aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => Real.exp_nonneg _)
      (hm r).aestronglyMeasurable, heμ r hr, he r hr]
