-- Prove2me | Theorems.hex_46.hex_a0.Thm_Auto_aux_abs_gaussianDifference_le
-- name    : Auto.aux_abs_gaussianDifference_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:20:54.172282+00:00
-- url     : https://prove2.me/theorems/46a09629-7638-5889-91c0-6945b81aaff6
-- title:
--   Auto: aux abs gaussian Difference le
-- statement:
--   This auxiliary triangle-inequality estimate isolates the two Gaussian terms in the
--   Gaussian-difference part of the `H` multiplier.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L514-L526
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L514-L526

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

theorem Auto.aux_abs_gaussianDifference_le {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) (j : ℤ) (v : RealPlane) :
    |gaussianDifference γ i j v| ≤
      gammaGaussian γ i (j - 1) v + gammaGaussian γ i j v := by sorry
