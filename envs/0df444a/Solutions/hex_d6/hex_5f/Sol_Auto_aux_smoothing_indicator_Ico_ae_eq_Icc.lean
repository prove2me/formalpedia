-- Prove2me | solution 1 for Auto.aux_smoothing_indicator_Ico_ae_eq_Icc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:51:06.844725+00:00
-- url     : https://prove2.me/submissions/4c0a7181-a555-4f4c-a1bc-4e29ee6d625c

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
theorem _root_.solution :
    aux_indicator (Set.Ico (0 : ℝ) 1) =ᵐ[volume]
      aux_indicator (Set.Icc (0 : ℝ) 1) := by
  filter_upwards [Ico_ae_eq_Icc (μ := volume) (a := (0 : ℝ)) (b := (1 : ℝ))] with x hx
  by_cases h : x ∈ Set.Ico (0 : ℝ) 1
  · have h' : x ∈ Set.Icc (0 : ℝ) 1 := by
      change Set.Ico (0 : ℝ) 1 x at h
      change Set.Icc (0 : ℝ) 1 x
      exact hx ▸ h
    simp [aux_indicator, h, h']
  · have h' : x ∉ Set.Icc (0 : ℝ) 1 := by
      intro hi
      apply h
      change Set.Icc (0 : ℝ) 1 x at hi
      change Set.Ico (0 : ℝ) 1 x
      rw [hx]
      exact hi
    simp [aux_indicator, h, h']
end Auto
