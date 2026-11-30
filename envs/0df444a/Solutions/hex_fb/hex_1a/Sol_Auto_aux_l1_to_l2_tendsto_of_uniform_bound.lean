-- Prove2me | solution 1 for Auto.aux_l1_to_l2_tendsto_of_uniform_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T20:13:27.121722+00:00
-- url     : https://prove2.me/submissions/a9f64772-295a-481f-bc5e-9a286b639e8b

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_5a.hex_3f.Thm_Auto_aux_eLpNorm_le_of_l1_linf_bounds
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
theorem _root_.solution
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (e : ι → ℝ → ℝ) (D : ℝ)
    (hInt : ∀ᶠ i in l, Integrable (e i))
    (hMeas : ∀ᶠ i in l, AEStronglyMeasurable (e i))
    (hBound : ∀ᶠ i in l, ∀ᵐ x : ℝ, ‖e i x‖ ≤ D)
    (hL1 : Tendsto (fun i => ∫ x : ℝ, ‖e i x‖) l (nhds 0)) :
    Tendsto (fun i => eLpNorm (e i) 2 volume) l (nhds 0) := by
  let A : ι → ℝ≥0∞ := fun i => ENNReal.ofReal (∫ x : ℝ, ‖e i x‖)
  let B : ℝ≥0∞ := ENNReal.ofReal D
  have hA : Tendsto A l (nhds 0) := by
    simpa [A] using ENNReal.tendsto_ofReal hL1
  have hAhalf : Tendsto (fun i => A i ^ ((2 : ℝ)⁻¹)) l (nhds 0) := by
    simpa using hA.ennrpow_const ((2 : ℝ)⁻¹)
  have hBfinite : B ^ (1 - (2 : ℝ)⁻¹) ≠ ∞ := by
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by simp [B])
  have hRight : Tendsto (fun i => A i ^ ((2 : ℝ)⁻¹) *
      B ^ (1 - (2 : ℝ)⁻¹)) l (nhds 0) := by
    simpa using ENNReal.Tendsto.mul_const hAhalf (Or.inr hBfinite)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds : Tendsto (fun _ : ι => (0 : ℝ≥0∞)) l (nhds 0)) hRight
  · filter_upwards [] with i
    exact bot_le
  · filter_upwards [hInt, hMeas, hBound] with i hiInt hiMeas hiBound
    have hOne : eLpNorm (e i) 1 volume ≤ A i := by
      exact Auto.aux_eLpNorm_one_le_of_integral_norm_le hiInt le_rfl
    have hTop : eLpNorm (e i) ∞ volume ≤ B := by
      exact Auto.aux_eLpNorm_top_le_of_bound hiBound
    simpa [A, B] using
      (Auto.aux_eLpNorm_le_of_l1_linf_bounds hiMeas (q := (2 : ℝ)) (by norm_num)
        hOne hTop)
end Auto
