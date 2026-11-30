-- Prove2me | Theorems.hex_2f.hex_62.Thm_Auto_aux_nMultiplierRho_positive_difference_bound
-- name    : Auto.aux_nMultiplierRho_positive_difference_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:09:23.196875+00:00
-- url     : https://prove2.me/theorems/2f626b40-6599-5108-85d1-40798ce2bc54
-- title:
--   Auto: aux n Multiplier Rho positive difference bound
-- statement:
--   The positive horizontal band of the four-scale N-kernel has the mean-difference estimate
--   needed for Gaussian domination.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L2837-L2949
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L2837-L2949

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

theorem Auto.aux_nMultiplierRho_positive_difference_bound {n : ℕ}
    (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1) (ι : MultiplierIndex γ)
    (i : Fin γ.k) (j : ℤ) (hzero : ι.1.1 ≠ 0) (hpositive : 0 < ι.1.1)
    (x y : ℝ) :
    |nMultiplierRho γ hkn ι i j (x + y) - nMultiplierRho γ hkn ι i j x| ≤
      C_standardBumpPropertiesTilde 0 2 * C_meanFourScaleGaussianKernel 2 *
        min 1 (2 * Real.pi *
          (((2 : ℝ) ^ ι.1.1 * γ.scales i 1 (j + (geometricDelta γ : ℤ)))⁻¹) * |y|) *
          (scaledBracketBump 2
            ((2 : ℝ) ^ ι.1.1 * γ.scales i 1 (j + (geometricDelta γ : ℤ))) (x + y) +
            scaledBracketBump 2
              ((2 : ℝ) ^ ι.1.1 * γ.scales i 1 (j + (geometricDelta γ : ℤ))) x) := by sorry
