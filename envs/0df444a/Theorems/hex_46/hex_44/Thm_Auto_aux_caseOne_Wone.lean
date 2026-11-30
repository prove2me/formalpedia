-- Prove2me | Theorems.hex_46.hex_44.Thm_Auto_aux_caseOne_Wone
-- name    : Auto.aux_caseOne_Wone
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:12:20.658134+00:00
-- url     : https://prove2.me/theorems/4644828f-1a4a-583c-8f62-cd9d8731a74d
-- title:
--   Auto: aux case One Wone
-- statement:
--   Coordinates of the first orthogonal transform at the case-one parametrization.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L3820-L3838
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L3820-L3838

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

theorem Auto.aux_caseOne_Wone (w0 w1 : ℝ) :
    W (1 : Fin 2) (w0 - w1, w0 + w1) =
      (Real.sqrt 2 * w0, Real.sqrt 2 * w1) := by sorry
