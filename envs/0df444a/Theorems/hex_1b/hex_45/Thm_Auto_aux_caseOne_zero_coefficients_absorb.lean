-- Prove2me | Theorems.hex_1b.hex_45.Thm_Auto_aux_caseOne_zero_coefficients_absorb
-- name    : Auto.aux_caseOne_zero_coefficients_absorb
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:44:04.099133+00:00
-- url     : https://prove2.me/theorems/1b45054a-63bc-57b4-8346-f7e1d7a2533c
-- title:
--   Auto: aux case One zero coefficients absorb
-- statement:
--   Uniformly absorbs the M₁ and M₂ coefficients of one orientation-zero occurrence
--   into the case-one max constant.  The slack is deliberately kept explicit for the outer
--   multiset summation.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L4111-L4160
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L4111-L4160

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

theorem Auto.aux_caseOne_zero_coefficients_absorb (S X Y : ℝ) (hS : 0 ≤ S)
    (hX : X ≤ C_twoBumpEstimate (3 / 2) (3 / 2) * S)
    (hY : Y ≤ 16 * C_bumpTriangle (-(1 / 2 : ℝ)) (1 / 2) (3 / 2) (3 / 2) *
      C_twoBumpEstimate (3 / 2) (3 / 2) * S) :
    X + Y ≤ 8 *
      max (C_twoBumpEstimate (3 / 2) (3 / 2) + 4)
        (4 * C_bumpTriangle (-(1 / 2 : ℝ)) (1 / 2) (3 / 2) (3 / 2) *
          C_twoBumpEstimate (3 / 2) (3 / 2)) * S := by sorry
