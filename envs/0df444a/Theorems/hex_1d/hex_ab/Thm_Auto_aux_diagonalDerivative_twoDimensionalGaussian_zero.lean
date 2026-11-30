-- Prove2me | Theorems.hex_1d.hex_ab.Thm_Auto_aux_diagonalDerivative_twoDimensionalGaussian_zero
-- name    : Auto.aux_diagonalDerivative_twoDimensionalGaussian_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:17:26.546447+00:00
-- url     : https://prove2.me/theorems/1dab74d0-90d6-5a27-8059-faf4803ab2e7
-- title:
--   Auto: aux diagonal Derivative two Dimensional Gaussian zero
-- statement:
--   This auxiliary product-rule identity evaluates the diagonal derivative of a two-dimensional
--   Gaussian in the identity orientation.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L157-L167
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L157-L167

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

theorem Auto.aux_diagonalDerivative_twoDimensionalGaussian_zero
    (t : Fin 2 → ℝ) (v : RealPlane) :
    aux_diagonalDerivative (twoDimensionalGaussian t 0) v =
      deriv (gaussianRescale (t 0)) v.1 * gaussianRescale (t 1) v.2 +
        gaussianRescale (t 0) v.1 * deriv (gaussianRescale (t 1)) v.2 := by sorry
