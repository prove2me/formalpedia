-- Prove2me | solution 1 for Auto.aux_phiThreeSmall.annulus_abs_lower
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T20:50:38.506128+00:00
-- url     : https://prove2.me/submissions/461fc850-5848-4989-b9d1-b43f871cde42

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
open Auto.aux_phiThreeSmall
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal
namespace Auto.aux_phiThreeSmall
theorem _root_.solution {x : ℝ} (hx : x ∈ aux_frequencyAnnulus) :
    1 / 4 ≤ |x| := by
  rcases hx with hx | hx
  · change x ∈ Set.Icc (-1 : ℝ) (-(1 / 4 : ℝ)) at hx
    rw [abs_of_nonpos (by linarith [hx.2])]
    linarith [hx.2]
  · change x ∈ Set.Icc (1 / 4 : ℝ) 1 at hx
    rw [abs_of_nonneg (by linarith [hx.1])]
    exact hx.1
end Auto.aux_phiThreeSmall
