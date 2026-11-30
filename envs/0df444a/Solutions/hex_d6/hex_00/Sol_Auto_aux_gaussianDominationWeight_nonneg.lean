-- Prove2me | solution 1 for Auto.aux_gaussianDominationWeight_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:20:17.389311+00:00
-- url     : https://prove2.me/submissions/eb7b1529-a6f4-484f-960e-3b0fbd48e4ac

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution (m : Fin 2 → ℕ) :
    0 ≤ aux_gaussianDominationWeight m := by
  unfold aux_gaussianDominationWeight
  exact Real.rpow_nonneg (by norm_num) _
end Auto
