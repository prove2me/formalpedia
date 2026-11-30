-- Prove2me | Theorems.hex_2c.hex_e8.Thm_Auto_aux_caseThree_scratch_caseThree_outer_raw
-- name    : Auto.aux_caseThree.scratch_caseThree_outer_raw
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:39:04.444312+00:00
-- url     : https://prove2.me/theorems/2ce86ac7-2318-53bc-a50a-e677e5ba7bf5
-- title:
--   aux case Three: scratch case Three outer raw
-- statement:
--   The direct central-band convolution is reduced to the six H-package occurrence
--   integrals, retaining both four-scale rho terms.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L12555-L12679
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L12555-L12679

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
open Filter Topology Metric
open Auto.aux_caseThree
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform

theorem Auto.aux_caseThree.scratch_caseThree_outer_raw {n : ℕ}
    (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1) (ι : MultiplierIndex γ)
    (i : Fin γ.k) (j : ℤ) (v : RealPlane) (hzero : ι.1.1 = 0) :
    |nMultiplier γ hkn ι i j v| ≤
      (C_standardBumpPropertiesTilde 0 2 * C_fourScaleGaussianKernel 2) *
        C_hKernelEstimateGaussianDomination *
        ((aux_hKernelGaussianMultiset γ i).map fun q =>
          ∫ p : ℝ,
            (scaledBracketBump 2 (γ.scales i 1 (j + ι.1.2 - 1)) p +
              scaledBracketBump 2 (γ.scales i 1 (j + ι.1.2)) p) *
              aux_kernelBracketProduct q j (v.1 - p, v.2 - p)).sum := by sorry
