-- Prove2me | solution 1 for criticalExponentialMomentOfDominatingSupremumDivergesV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T16:42:13.583908+00:00
-- url     : https://prove2.me/submissions/d9710649-73f4-4a8e-96fc-c9941c60ec96

import Mathlib
open MeasureTheory Filter Set
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (M : Ω → ℝ) (hM : AEMeasurable M P)
    (hX : ∀ n, AEMeasurable (X n) P)
    (hDom : ∀ᵐ w ∂P, ∀ n, X n w ≤ M w)
    (hDown : ∀ᵐ w ∂P, Tendsto (fun n => X n w) atTop atBot)
    (ν : ℝ) (hν : 0 < ν)
    (hMass : ∀ n, (∫ w, Real.exp (ν * X n w) ∂P) = 1) :
    (∫⁻ w, ENNReal.ofReal (Real.exp (ν*M w)) ∂P) = ⊤ := by
  by_contra hfin
  let F (n : ℕ) (w : Ω) := Real.exp (ν * X n w)
  let B (w : Ω) := Real.exp (ν * M w)
  have hBm : AEMeasurable B P :=
    Real.continuous_exp.measurable.comp_aemeasurable (aemeasurable_const.mul hM)
  have hFi (n : ℕ) : AEStronglyMeasurable (F n) P :=
    (Real.continuous_exp.measurable.comp_aemeasurable (aemeasurable_const.mul (hX n))).aestronglyMeasurable
  have hBi : Integrable B P :=
    ⟨hBm.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => Real.exp_nonneg _)).mpr
        (lt_top_iff_ne_top.mpr hfin)⟩
  have hBnd (n : ℕ) : ∀ᵐ w ∂P, ‖F n w‖ ≤ B w := by
    filter_upwards [hDom] with w hw
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hw n) hν.le)
  have hlim : ∀ᵐ w ∂P, Tendsto (fun n => F n w) atTop (𝓝 0) := by
    filter_upwards [hDown] with w hw
    apply Real.tendsto_exp_atBot.comp
    apply tendsto_atBot.mpr
    intro b
    filter_upwards [(tendsto_atBot.mp hw) (b/ν)] with n hn
    exact mul_comm (X n w) ν ▸ (le_div_iff₀ hν).mp hn
  have h := tendsto_integral_of_dominated_convergence (μ := P) (F := F) (f := fun _ => 0) B hFi hBi hBnd hlim
  have hx : (fun n => ∫ w, F n w ∂P) = (fun _ => (1 : ℝ)) := funext hMass
  rw [hx,integral_zero] at h
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)
