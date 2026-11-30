-- Prove2me | solution 1 for Auto.smoothingDecomp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:13:45.069962+00:00
-- url     : https://prove2.me/submissions/d022bc80-87f5-49b7-9da6-073410eed22e

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_34.hex_4f.Thm_Auto_aux_indicator_Icc_data
public import Theorems.hex_d8.hex_c0.Thm_Auto_aux_smoothing_G_integrable
public import Theorems.hex_e5.hex_6d.Thm_Auto_aux_smoothingPartialSum_finite_algebra
public import Theorems.hex_de.hex_00.Thm_Auto_aux_smoothing_realRescaled_integrable
public import Theorems.hex_7c.hex_dd.Thm_Auto_aux_smoothing_G_high_scale_tail
public import Theorems.hex_1c.hex_7a.Thm_Auto_aux_smoothing_Ico_approximate_identity

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution (b : windowBasedBumpFunctions) :
    aux_convergesInL2 (windowBasedBumpFunctions.smoothingPartialSum b)
      (aux_indicator (Set.Icc 0 1)) := by
  have hmain := aux_smoothing_Ico_approximate_identity b
  have htail := aux_smoothing_G_high_scale_tail b
  have htail' : Tendsto (fun N : ℕ => eLpNorm
      (aux_realConvolution (aux_smoothing_G b)
        (aux_smoothing_R b ((N : ℤ) + 1))) 2 volume) atTop (nhds 0) := by
    apply Tendsto.congr' ?_ htail
    filter_upwards [] with N
    congr 2
  have hsum : Tendsto (fun N : ℕ =>
      eLpNorm (fun x : ℝ => aux_realConvolution (aux_indicator (Set.Ico 0 1))
        (aux_smoothing_R b (-(N : ℤ))) x - aux_indicator (Set.Icc 0 1) x) 2 volume +
      eLpNorm (aux_realConvolution (aux_smoothing_G b)
        (aux_smoothing_R b ((N : ℤ) + 1))) 2 volume) atTop (nhds 0) := by
    simpa using hmain.add htail'
  unfold aux_convergesInL2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (nhds 0))
    hsum
  · filter_upwards [] with N
    exact bot_le
  · filter_upwards [eventually_ge_atTop 1] with N hN
    rw [aux_smoothingPartialSum_finite_algebra b N hN]
    let A : ℝ → ℝ := fun x ↦ aux_realConvolution (aux_indicator (Set.Ico 0 1))
      (aux_smoothing_R b (-(N : ℤ))) x
    let B : ℝ → ℝ := fun x ↦ aux_realConvolution (aux_smoothing_G b)
      (aux_smoothing_R b ((N : ℤ) + 1)) x
    have hA : Integrable A := by
      dsimp [A, aux_smoothing_R]
      exact aux_smoothing_indicator_Ico_integrable.integrable_convolution
        (ContinuousLinearMap.mul ℝ ℝ)
        (aux_smoothing_realRescaled_integrable _ _ b.phi0.integrable
          (zpow_pos (by norm_num) _))
    have hB : Integrable B := by
      dsimp [B, aux_smoothing_R]
      exact (aux_smoothing_G_integrable b).integrable_convolution
        (ContinuousLinearMap.mul ℝ ℝ)
        (aux_smoothing_realRescaled_integrable _ _ b.phi0.integrable
          (zpow_pos (by norm_num) _))
    have hIcc : Integrable (aux_indicator (Set.Icc (0 : ℝ) 1)) :=
      aux_indicator_Icc_data.1
    have hrearrange : (fun x ↦ A x - B x - aux_indicator (Set.Icc 0 1) x) =
        fun x ↦ (A x - aux_indicator (Set.Icc 0 1) x) - B x := by
      funext x
      ring
    rw [show (fun x ↦
      (fun x ↦ A x - B x) x - aux_indicator (Set.Icc 0 1) x) =
        fun x ↦ A x - B x - aux_indicator (Set.Icc 0 1) x by rfl,
      hrearrange]
    exact eLpNorm_sub_le (hA.sub hIcc).aestronglyMeasurable hB.aestronglyMeasurable (by norm_num)
end Auto
