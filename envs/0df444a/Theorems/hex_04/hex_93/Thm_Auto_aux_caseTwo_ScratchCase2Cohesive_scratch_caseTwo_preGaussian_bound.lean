-- Prove2me | Theorems.hex_04.hex_93.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwo_preGaussian_bound
-- name    : Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwo_preGaussian_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:22:29.457081+00:00
-- url     : https://prove2.me/theorems/0493e2a3-8406-5de4-848c-1b37dbdfeaa3
-- title:
--   Scratch Case2 Cohesive: scratch case Two pre Gaussian bound
-- statement:
--   The Scratch Case2 Cohesive construction uses the scratch case Two pre Gaussian bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L11533-L11607
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L11533-L11607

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
open Auto.aux_caseTwo
open Auto.aux_caseTwo.ScratchCase2Cohesive
open ScratchCase2Witness

theorem Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwo_preGaussian_bound {n : ℕ}
    (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1) (ι : MultiplierIndex γ)
    (i : Fin γ.k) (j : ℤ) (v : RealPlane) (hnegative : ι.1.1 < 0) :
    |nMultiplier γ hkn ι i j v| ≤
      C_hKernelDerivativeEstimateGaussianDomination *
        ((27 * C_standardBumpPropertiesTilde 0 3 * C_fourScaleGaussianKernel 3 *
          C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2) *
          Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2)) *
        ∑ b ∈ ScratchCase2Witness.caseTwoB,
          aux_kernelBracketProduct
            (ScratchCase2Witness.caseTwoSlotNat γ i (scratch_caseTwoLambda γ ι i) b) j v := by sorry
