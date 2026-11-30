-- Prove2me | solution 1 for Auto.phiThreeSchwartz_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:10:29.773134+00:00
-- url     : https://prove2.me/submissions/854e822e-389a-48b1-a6fc-aa604cf47bff

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution (b : windowBasedBumpFunctions) (k : ℤ) (x : ℝ) :
    phiThreeSchwartz b k x = windowBasedBumpFunctions.phiThree b k x := by
  have hPhi := Classical.choose_spec (aux_TphiThree_phiThree_schwartz b k)
  simp only [phiThreeSchwartz, SchwartzMap.postcompCLM_apply]
  rw [hPhi]
  simp
end Auto
