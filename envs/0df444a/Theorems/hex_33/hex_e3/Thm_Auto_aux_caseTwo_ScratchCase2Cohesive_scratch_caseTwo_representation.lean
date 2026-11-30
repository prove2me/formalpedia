-- Prove2me | Theorems.hex_33.hex_e3.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwo_representation
-- name    : Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwo_representation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:20:22.413356+00:00
-- url     : https://prove2.me/theorems/33e3d32c-436b-4bde-b15d-2cd11ebfaf88
-- title:
--   Scratch Case2 Cohesive: scratch case Two representation
-- statement:
--   The Scratch Case2 Cohesive construction uses the scratch case Two representation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L11376-L11460
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L11376-L11460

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

theorem Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwo_representation {n : ℕ}
    (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1) (ι : MultiplierIndex γ)
    (i : Fin γ.k) (j : ℤ) (v : RealPlane) (hnegative : ι.1.1 < 0)
    (P : Multiset (SequencePair × Fin 2)) (hP : aux_HKernelDerivativeGaussianBound γ i P) :
    nMultiplier γ hkn ι i j v = ∫ p : ℝ,
      scratch_caseTwoPrimitive γ hkn ι i j p *
        aux_diagonalDerivative (hMultiplier γ i j) (v.1 - p, v.2 - p) := by sorry
