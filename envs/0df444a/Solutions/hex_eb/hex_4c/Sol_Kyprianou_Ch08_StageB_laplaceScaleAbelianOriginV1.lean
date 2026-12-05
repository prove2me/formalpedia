-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.laplaceScaleAbelianOriginV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:40:43.466668+00:00
-- url     : https://prove2.me/submissions/5ded428e-89d6-4234-96a9-f6316e5de0f9

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open MeasureTheory Filter Set Topology
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution (W : ℝ → ℝ) (hWm : Measurable W)
    (hWc : ContinuousWithinAt W (Ici (0 : ℝ)) 0)
    (hWpos : ∀ x ≥ 0, 0 ≤ W x) (hMono : MonotoneOn W (Ici (0 : ℝ)))
    (b : ℝ) (hb : 0 < b)
    (hI : IntegrableOn (fun x => Real.exp (-b*x)*W x) (Ioi (0 : ℝ)) volume) :
    Tendsto (fun β : ℝ => β * (∫ x in Ioi (0 : ℝ), Real.exp (-β*x)*W x)) atTop (𝓝 (W 0)) := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F (β x : ℝ) := Real.exp (-x)*W (x/β)
  let G (x : ℝ) := Real.exp (-x)*W 0
  have hEq (β : ℝ) (hβ : 0 < β) (x : ℝ) :
      F β x = (fun y : ℝ => Real.exp (-β*y)*W y) (β⁻¹*x) := by
    dsimp [F]
    rw [div_eq_inv_mul]
    congr 2
    field_simp [hβ.ne']
  have hB : Integrable (F b) μ := by
    have h := (integrableOn_Ioi_comp_mul_left_iff (fun x => Real.exp (-b*x)*W x) 0 (inv_pos.mpr hb))
    simp only [inv_inv,mul_zero] at h
    change IntegrableOn (fun x => F b x) (Ioi 0) volume
    simpa only [← hEq b hb] using h.mpr hI
  have hMass : Tendsto (fun β => ∫ x, F β x ∂μ) atTop (𝓝 (∫ x, G x ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (μ := μ) (F := F) (f := G) (F b) ?_ ?_ hB ?_
    · exact Eventually.of_forall fun β => ((Real.continuous_exp.comp continuous_neg).measurable.mul
        (hWm.comp (measurable_id.div_const β))).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop b] with β hβ
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with x hx
      have hx0 : 0 < x := hx
      have hβp := hb.trans_le hβ
      have hb0 : 0 ≤ x/b := div_nonneg hx0.le hb.le
      have hβ0 : 0 ≤ x/β := div_nonneg hx0.le hβp.le
      change ‖Real.exp (-x)*W (x/β)‖ ≤ Real.exp (-x)*W (x/b)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hWpos _ hβ0))]
      exact mul_le_mul_of_nonneg_left
        (hMono hβ0 hb0 (div_le_div_of_nonneg_left hx0.le hb hβ)) (Real.exp_nonneg _)
    · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with x hx
      have hx0 : 0 < x := hx
      have hzero : Tendsto (fun β : ℝ => x/β) atTop (𝓝 (0 : ℝ)) := by
        simpa only [div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul x
      have hside : Tendsto (fun β : ℝ => x/β) atTop (𝓝[Ici (0 : ℝ)] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨hzero,by
          filter_upwards [eventually_ge_atTop b] with β hβ
          exact div_nonneg hx0.le (hb.le.trans hβ)⟩
      exact (hWc.tendsto.comp hside).const_mul (Real.exp (-x))
  have hG : (∫ x, G x ∂μ) = W 0 := by
    change (∫ x in Ioi (0 : ℝ), Real.exp (-x)*W 0) = W 0
    rw [integral_mul_const,integral_exp_neg_Ioi_zero,one_mul]
  rw [hG] at hMass
  refine hMass.congr' ?_
  filter_upwards [eventually_ge_atTop b] with β hβ
  have hβp := hb.trans_le hβ
  change (∫ x in Ioi (0 : ℝ), F β x) = _
  let k := fun x : ℝ => Real.exp (-β*x)*W x
  have he : (∫ x in Ioi (0 : ℝ), F β x) = ∫ x in Ioi (0 : ℝ), k (β⁻¹*x) :=
    setIntegral_congr_fun measurableSet_Ioi (fun x _ => hEq β hβp x)
  rw [he, integral_comp_mul_left_Ioi k 0 (inv_pos.mpr hβp),inv_inv,mul_zero,smul_eq_mul]
