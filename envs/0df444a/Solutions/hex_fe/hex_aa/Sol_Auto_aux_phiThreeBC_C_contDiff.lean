-- Prove2me | solution 1 for Auto.aux_phiThreeBC.C_contDiff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:10:54.025374+00:00
-- url     : https://prove2.me/submissions/bf52627e-bf9d-4543-b2bc-ec388a0f0e26

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_3b.hex_d8.Thm_Auto_aux_phiThreeBC_F_contDiff
public import Theorems.hex_7e.hex_09.Thm_Auto_aux_phiThreeBC_C_eq

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
open Auto.aux_phiThreeBC
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal
namespace Auto.aux_phiThreeBC
theorem _root_.solution (b : windowBasedBumpFunctions) : ContDiff ℝ 3 (C b) := by
  rw [C_eq]
  exact (F_contDiff b).sub ((F_contDiff b).comp (contDiff_const.mul contDiff_id))
end Auto.aux_phiThreeBC
