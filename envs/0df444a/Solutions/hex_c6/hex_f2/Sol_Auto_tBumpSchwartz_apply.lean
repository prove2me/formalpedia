-- Prove2me | solution 1 for Auto.tBumpSchwartz_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:58:05.512389+00:00
-- url     : https://prove2.me/submissions/4879d445-4754-4cc3-b03c-bbfa225bcfa0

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
theorem _root_.solution (phi : SchwartzMap ℝ ℝ) (x : ℝ) :
    tBumpSchwartz phi x = aux_sd_T (fun u : ℝ ↦ phi u) x := by
  change SchwartzMap.derivCLM ℝ ℝ
      (SchwartzMap.smulLeftCLM ℝ (fun u : ℝ ↦ u) phi) x = _
  simp only [SchwartzMap.derivCLM_apply, aux_sd_T]
  congr 1
  funext z
  rw [SchwartzMap.smulLeftCLM_apply_apply (by fun_prop)]
  simp only [smul_eq_mul]
end Auto
