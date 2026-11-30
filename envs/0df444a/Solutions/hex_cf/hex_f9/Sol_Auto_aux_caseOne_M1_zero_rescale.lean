-- Prove2me | solution 1 for Auto.aux_caseOne_M1_zero_rescale
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:10:42.542761+00:00
-- url     : https://prove2.me/submissions/77003456-bf74-4d8a-b464-eacd30998095

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_24.hex_bc.Thm_Auto_aux_caseOne_scaledBracketBumpReal_simul_rescale

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution (w0 w1 lam t0 t1 : ℝ) :
    scaledBracketBumpReal (3 / 2 : ℝ) lam w0 *
        scaledBracketBumpReal (3 / 2 : ℝ) (max t0 t1) (2 * w1) =
      scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * lam) (Real.sqrt 2 * w0) *
        scaledBracketBumpReal (3 / 2 : ℝ) ((max t0 t1) / Real.sqrt 2)
          (Real.sqrt 2 * w1) := by
  have hsqrt : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hfirst := aux_caseOne_scaledBracketBumpReal_simul_rescale
    (3 / 2 : ℝ) (Real.sqrt 2) lam w0 hsqrt
  have hsecond := aux_caseOne_scaledBracketBumpReal_simul_rescale
    (3 / 2 : ℝ) (Real.sqrt 2) ((max t0 t1) / Real.sqrt 2)
      (Real.sqrt 2 * w1) hsqrt
  have hfirst' :
      Real.sqrt 2 * scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * lam)
        (Real.sqrt 2 * w0) = scaledBracketBumpReal (3 / 2 : ℝ) lam w0 := by
    exact hfirst
  have hsecond' :
      Real.sqrt 2 * scaledBracketBumpReal (3 / 2 : ℝ) (max t0 t1) (2 * w1) =
        scaledBracketBumpReal (3 / 2 : ℝ) ((max t0 t1) / Real.sqrt 2)
          (Real.sqrt 2 * w1) := by
    have hscale : Real.sqrt 2 * ((max t0 t1) / Real.sqrt 2) = max t0 t1 := by
      field_simp [ne_of_gt hsqrt]
    have harg : Real.sqrt 2 * (Real.sqrt 2 * w1) = 2 * w1 := by
      calc
        Real.sqrt 2 * (Real.sqrt 2 * w1) = (Real.sqrt 2)^2 * w1 := by ring
        _ = 2 * w1 := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hscale, harg] at hsecond
    exact hsecond
  rw [← hfirst', ← hsecond']
  ring
end Auto
