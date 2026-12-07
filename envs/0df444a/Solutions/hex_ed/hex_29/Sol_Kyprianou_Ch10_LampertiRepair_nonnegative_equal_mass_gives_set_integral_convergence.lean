-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.nonnegative_equal_mass_gives_set_integral_convergence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T17:46:42.232595+00:00
-- url     : https://prove2.me/submissions/a0886b81-2d99-4fe1-9a86-92e5f1d50793

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

open MeasureTheory Filter Set
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F : ℕ → Ω → ℝ) (f : Ω → ℝ) (hF : ∀ n, Integrable (F n) P) (hf : Integrable f P)
    (hFn : ∀ n w, 0 ≤ F n w) (hfn : ∀ w, 0 ≤ f w)
    (hL : ∀ᵐ w ∂P, Tendsto (fun n => F n w) atTop (𝓝 (f w)))
    (hMean : ∀ n, (∫ w, F n w ∂P) = ∫ w, f w ∂P) (A : Set Ω) :
    Tendsto (fun n => ∫ w in A, F n w ∂P) atTop (𝓝 (∫ w in A, f w ∂P)) := by
  let G (n : ℕ) (w : Ω) := min (F n w) (f w)
  have hGint (n : ℕ) : Integrable (G n) P := (hF n).inf hf
  have hG : Tendsto (fun n => ∫ w, G n w ∂P) atTop (𝓝 (∫ w, f w ∂P)) := by
    refine tendsto_integral_of_dominated_convergence f
      (fun n => (hGint n).aestronglyMeasurable) hf (fun n => ?_) ?_
    · exact Eventually.of_forall fun w => by
        rw [Real.norm_of_nonneg (le_min (hFn n w) (hfn w))]
        exact min_le_right _ _
    · filter_upwards [hL] with w hw
      simpa only [min_self] using hw.min (tendsto_const_nhds : Tendsto (fun _ : ℕ => f w) atTop (𝓝 (f w)))
  let I := ∫ w, f w ∂P
  have hEquals (n : ℕ) : (∫ w, ‖F n w - f w‖ ∂P) = (I+I)-2*(∫ w, G n w ∂P) := by
    have H (w : Ω) : ‖F n w - f w‖ = F n w + f w - 2*G n w := by
      rw [Real.norm_eq_abs]
      by_cases hw : F n w ≤ f w
      · rw [abs_of_nonpos (sub_nonpos.mpr hw)]
        simp only [G,min_eq_left hw]
        linarith
      · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hw))]
        simp only [G,min_eq_right (le_of_not_ge hw)]
        linarith
    simp_rw [H]
    change (∫ w, (F n+f) w - 2*G n w ∂P) = _
    rw [integral_sub ((hF n).add hf) ((hGint n).const_mul 2)]
    simp only [Pi.add_apply]
    rw [integral_add (hF n) hf,integral_const_mul,hMean n]
  have hS : Tendsto (fun n => ∫ w, ‖F n w - f w‖ ∂P) atTop (𝓝 0) := by
    simp_rw [hEquals]
    have H := (tendsto_const_nhds : Tendsto (fun _ : ℕ => I+I) atTop (𝓝 (I+I))).sub
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2)).mul hG)
    have hI : I + I - 2 * I = 0 := by linarith
    change Tendsto (fun n => (I+I)-2*(∫ w, G n w ∂P)) atTop (𝓝 (I+I-2*I)) at H
    rwa [hI] at H
  have hEnv (n : ℕ) : (∫⁻ w, ‖F n w - f w‖ₑ ∂P) =
      ENNReal.ofReal (∫ w, ‖F n w - f w‖ ∂P) := by
    have H := (ofReal_integral_eq_lintegral_ofReal ((hF n).sub hf).norm
      (Eventually.of_forall (fun w => norm_nonneg ((F n - f) w)))).symm
    exact (lintegral_congr (fun w => (by rw [Real.enorm_eq_ofReal_abs, Real.norm_eq_abs]; rfl))).trans H
  refine tendsto_setIntegral_of_L1 f hf.aestronglyMeasurable (Eventually.of_forall hF) ?_ A
  simp_rw [hEnv]
  simpa only [ENNReal.ofReal_zero,Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hS
