-- Prove2me | solution 1 for Auto.aux_smoothing_scaled_convolution_tendsto_L2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T20:40:19.31198+00:00
-- url     : https://prove2.me/submissions/5dfb8d3e-43a1-4eae-9049-11aeec1cf483

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_4c.hex_bc.Thm_Auto_aux_smoothing_interp_l1_bound_linf_tendsto
public import Theorems.hex_de.hex_00.Thm_Auto_aux_smoothing_realRescaled_integrable
public import Theorems.hex_7e.hex_34.Thm_Auto_aux_smoothing_realRescaled_integral_norm
public import Theorems.hex_a8.hex_1f.Thm_Auto_aux_smoothing_raw_convolution_l1_bound
public import Theorems.hex_9e.hex_24.Thm_Auto_aux_smoothing_raw_convolution_linf_scaled_bound
public import Theorems.hex_33.hex_33.Thm_Auto_aux_smoothing_dyadic_zpow_inv_tendsto_zero
public import Theorems.hex_b1.hex_83.Thm_Auto_aux_eLpNorm_one_le_of_integral_norm_le
public import Theorems.hex_76.hex_2b.Thm_Auto_aux_eLpNorm_top_le_of_bound


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution (f psi : ℝ → ℝ)
    (hf : Integrable f) (hpsi : Integrable psi) (hpsim : Measurable psi)
    (C : ℝ) (hC : ∀ y, |psi y| ≤ C) :
    Tendsto (fun N : ℕ => eLpNorm
      (aux_realConvolution f (aux_realRescaled ((2 : ℝ) ^ (N : ℤ)) psi))
      2 volume) atTop (nhds 0) := by
  let t : ℕ → ℝ := fun N => (2 : ℝ) ^ (N : ℤ)
  let e : ℕ → ℝ → ℝ := fun N => aux_realConvolution f (aux_realRescaled (t N) psi)
  let A : ℝ≥0∞ := ENNReal.ofReal ((∫ x : ℝ, ‖f x‖) * (∫ x : ℝ, ‖psi x‖))
  have ht (N : ℕ) : 0 < t N := by
    dsimp [t]
    positivity
  have hInt (N : ℕ) : Integrable (e N) := by
    dsimp [e]
    exact hf.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ)
      (aux_smoothing_realRescaled_integrable psi (t N) hpsi (ht N))
  have hOne : ∀ᶠ N : ℕ in atTop, eLpNorm (e N) 1 volume ≤ A := by
    filter_upwards [] with N
    apply Auto.aux_eLpNorm_one_le_of_integral_norm_le (hInt N)
    dsimp [e, A]
    calc
      (∫ x : ℝ, ‖aux_realConvolution f (aux_realRescaled (t N) psi) x‖) ≤
          (∫ x : ℝ, ‖f x‖) * (∫ x : ℝ, ‖aux_realRescaled (t N) psi x‖) :=
        aux_smoothing_raw_convolution_l1_bound f (aux_realRescaled (t N) psi) hf
          (aux_smoothing_realRescaled_integrable psi (t N) hpsi (ht N))
      _ = (∫ x : ℝ, ‖f x‖) * (∫ x : ℝ, ‖psi x‖) := by
        rw [aux_smoothing_realRescaled_integral_norm psi (t N) (ht N)]
  have hinv : Tendsto (fun N : ℕ => (t N)⁻¹) atTop (nhds 0) := by
    simpa [t] using aux_smoothing_dyadic_zpow_inv_tendsto_zero
  have hD : Tendsto (fun N : ℕ => (C * (t N)⁻¹) * ∫ x : ℝ, ‖f x‖)
      atTop (nhds 0) := by
    simpa using ((tendsto_const_nhds.mul hinv).mul
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => ∫ x : ℝ, ‖f x‖) atTop
        (nhds (∫ x : ℝ, ‖f x‖))))
  have hTop : Tendsto (fun N : ℕ => eLpNorm (e N) ∞ volume) atTop (nhds 0) := by
    have hD' : Tendsto (fun N : ℕ => ENNReal.ofReal
        ((C * (t N)⁻¹) * ∫ x : ℝ, ‖f x‖)) atTop (nhds 0) := by
      simpa using ENNReal.tendsto_ofReal hD
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (nhds 0)) hD'
    · filter_upwards [] with N
      exact bot_le
    · filter_upwards [] with N
      apply Auto.aux_eLpNorm_top_le_of_bound
      filter_upwards [] with x
      dsimp [e]
      exact aux_smoothing_raw_convolution_linf_scaled_bound f psi hf hpsim C (t N) x hC (ht N)
  have hMeas : ∀ᶠ N : ℕ in atTop, AEStronglyMeasurable (e N) := by
    filter_upwards [] with N
    exact (hInt N).aestronglyMeasurable
  have hAfin : A ≠ ∞ := by simp [A]
  exact aux_smoothing_interp_l1_bound_linf_tendsto e A hAfin hMeas hOne hTop
end Auto
