-- Prove2me | solution 1 for Auto.aux_smoothing_Ico_mul_R_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T20:22:50.821773+00:00
-- url     : https://prove2.me/submissions/3038e75a-e5d8-444a-81db-93b2ee30635f

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_0d.hex_e7.Thm_Auto_aux_char_realRescaled_continuous

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution
    (b : windowBasedBumpFunctions) (ell : ℤ) (x : ℝ) :
    Integrable (fun y : ℝ => aux_indicator (Set.Ico 0 1) y *
      aux_smoothing_R b ell (x - y)) := by
  have hcont : Continuous (fun y : ℝ => aux_smoothing_R b ell (x - y)) := by
    dsimp [aux_smoothing_R]
    exact (aux_char_realRescaled_continuous _ _ b.phi0.continuous).comp
      (continuous_const.sub continuous_id)
  rw [show (fun y : ℝ => aux_indicator (Set.Ico 0 1) y *
      aux_smoothing_R b ell (x - y)) =
      Set.indicator (Set.Ico (0 : ℝ) 1) (fun y => aux_smoothing_R b ell (x - y)) by
        funext y
        simp [aux_indicator, Set.indicator_apply],
    MeasureTheory.integrable_indicator_iff measurableSet_Ico]
  exact (hcont.integrableOn_Icc (a := (0 : ℝ)) (b := 1)).mono_set Ico_subset_Icc_self
end Auto
