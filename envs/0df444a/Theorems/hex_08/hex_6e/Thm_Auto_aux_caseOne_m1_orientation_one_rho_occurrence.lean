-- Prove2me | Theorems.hex_08.hex_6e.Thm_Auto_aux_caseOne_m1_orientation_one_rho_occurrence
-- name    : Auto.aux_caseOne_m1_orientation_one_rho_occurrence
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:14:38.482284+00:00
-- url     : https://prove2.me/theorems/086e513f-d089-555b-b743-6e02010d56fc
-- title:
--   Auto: aux case One m1 orientation one rho occurrence
-- statement:
--   The rho-difference estimate applied to one orientation-one H occurrence.
--   The supplied `hminloss` is exactly the scale-ratio consequence of membership in
--   the H-package distance ball; the conclusion is in the M₁ coordinates shared by
--   the five-slot case-one package.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L6718-L6917
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L6718-L6917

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

theorem Auto.aux_caseOne_m1_orientation_one_rho_occurrence {n : ℕ}
    (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1) (ι : MultiplierIndex γ)
    (i : Fin γ.k) (j : ℤ) (hzero : ι.1.1 ≠ 0) (hpositive : 0 < ι.1.1)
    (q : SequencePair × Fin 2) (hq₀ : SpacedSequence (q.1 0))
    (hq₁ : SpacedSequence (q.1 1)) (hqu : q.2 = 1) (lambda r : ℝ)
    (hlambda : lambda = (2 : ℝ) ^ ι.1.1 * γ.scales i 1 (j + (geometricDelta γ : ℤ)))
    (hr : 0 ≤ r)
    (hminloss : ∀ p : ℝ, min 1 (lambda⁻¹ * |p|) ≤
      r * Real.sqrt (1 + (q.1 0 j)⁻¹ * |p|))
    (ht₀lambda : q.1 0 j ≤ lambda) (w₀ w₁ : ℝ) :
    (∫ p : ℝ,
      |nMultiplierRho γ hkn ι i j (w₀ + p) - nMultiplierRho γ hkn ι i j w₀| *
        aux_kernelBracketProduct q j (-w₁ - p, w₁ - p)) ≤
      (4 * Real.pi * C_standardBumpPropertiesTilde 0 2 *
        C_meanFourScaleGaussianKernel 2 * (C_twoBumpEstimate (3 / 2) (3 / 2) + 4)) * r *
          (scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * lambda) (Real.sqrt 2 * w₀) *
            scaledBracketBumpReal (3 / 2 : ℝ) (q.1 1 j) (Real.sqrt 2 * w₁)) := by sorry
