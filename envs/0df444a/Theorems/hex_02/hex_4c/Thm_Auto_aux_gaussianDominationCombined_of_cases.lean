-- Prove2me | Theorems.hex_02.hex_4c.Thm_Auto_aux_gaussianDominationCombined_of_cases
-- name    : Auto.aux_gaussianDominationCombined_of_cases
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:08:45.493577+00:00
-- url     : https://prove2.me/theorems/024c0790-b28a-543a-af00-cf8fb5831206
-- title:
--   Auto: aux gaussian Domination Combined of cases
-- statement:
--   Combines the three multiplier-index cases once each has been established at the
--   common Gaussian-domination constant.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L2785-L2802
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L2785-L2802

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

theorem Auto.aux_gaussianDominationCombined_of_cases {n : ℕ}
    (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1) (i : Fin γ.k)
    (hpositive : ∀ ι : MultiplierIndex γ,
      0 < ι.1.1 → ι.1.2 = 0 →
        aux_GaussianDominationConclusion γ hkn i ι C_gaussianDominationCombined)
    (hnegative : ∀ ι : MultiplierIndex γ,
      ι.1.1 < 0 → ι.1.2 = 0 →
        aux_GaussianDominationConclusion γ hkn i ι C_gaussianDominationCombined)
    (hzero : ∀ ι : MultiplierIndex γ,
      ι.1.1 = 0 → ι.1.2.natAbs ≤ geometricDelta γ →
        aux_GaussianDominationConclusion γ hkn i ι C_gaussianDominationCombined) :
    ∀ ι : MultiplierIndex γ,
      aux_GaussianDominationConclusion γ hkn i ι C_gaussianDominationCombined := by sorry
