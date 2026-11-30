-- Prove2me | solution 1 for Auto.aux_gaussianRescale_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:28:44.358427+00:00
-- url     : https://prove2.me/submissions/42042e93-3972-468b-a57c-75c6226707aa

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_9f.hex_40.Thm_Auto_aux_gaussian_pos


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution {t : ℝ} (ht : 0 < t) (x : ℝ) :
    0 ≤ gaussianRescale t x := by
  unfold gaussianRescale
  exact mul_nonneg (inv_nonneg.mpr ht.le) (aux_gaussian_pos _).le
end Auto
