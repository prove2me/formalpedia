-- Prove2me | solution 1 for Auto.aux_scaledBracketBumpReal_simul_rescale
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:10:10.623739+00:00
-- url     : https://prove2.me/submissions/0b73d135-2f06-46bb-897b-762cde86db2f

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
theorem _root_.solution (N c s x : ℝ) (hc : 0 < c) :
    c * scaledBracketBumpReal N (c * s) (c * x) = scaledBracketBumpReal N s x :=
  aux_caseOne_scaledBracketBumpReal_simul_rescale N c s x hc
end Auto
