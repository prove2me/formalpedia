-- Prove2me | solution 1 for Auto.aux_thetaDecay_bracket_half
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T20:33:10.895379+00:00
-- url     : https://prove2.me/submissions/44120408-89cc-4694-9f6b-5a04a5eb428b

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
theorem _root_.solution (u : ℝ) :
    bracketBump (u / 2) ≤ 2 * bracketBump u := by
  rw [bracketBump, bracketBump]
  rw [show |u / 2| = |u| / 2 by
    rw [abs_div]
    norm_num]
  rw [show (1 + |u| / 2)⁻¹ = 1 / (1 + |u| / 2) by field_simp,
    show 2 * (1 + |u|)⁻¹ = 2 / (1 + |u|) by field_simp]
  apply (div_le_div_iff₀ (by positivity : 0 < 1 + |u| / 2)
    (by positivity : 0 < 1 + |u|)).2
  nlinarith [abs_nonneg u]
end Auto
