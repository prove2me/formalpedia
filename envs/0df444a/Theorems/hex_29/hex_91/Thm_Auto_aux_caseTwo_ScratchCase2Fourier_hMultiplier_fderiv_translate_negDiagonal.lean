-- Prove2me | Theorems.hex_29.hex_91.Thm_Auto_aux_caseTwo_ScratchCase2Fourier_hMultiplier_fderiv_translate_negDiagonal
-- name    : Auto.aux_caseTwo.ScratchCase2Fourier.hMultiplier_fderiv_translate_negDiagonal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:38:35.101787+00:00
-- url     : https://prove2.me/theorems/29910eaa-0229-5f65-a8e2-2c8e2f41fa10
-- title:
--   Scratch Case2 Fourier: h Multiplier fderiv translate neg Diagonal
-- statement:
--   The Scratch Case2 Fourier construction uses the h Multiplier fderiv translate neg Diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L8333-L8339
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L8333-L8339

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
open Auto.aux_caseTwo.ScratchCase2Fourier

theorem Auto.aux_caseTwo.ScratchCase2Fourier.hMultiplier_fderiv_translate_negDiagonal {n : ℕ}
    (gamma : GeometricParameters n) (i : Fin gamma.k) (j : ℤ)
    (w : ℝ × ℝ) (p : ℝ) :
    fderiv ℝ (fun q : ℝ => hMultiplier gamma i j (w.1 - q, w.2 - q)) p 1 =
      -aux_diagonalDerivative (hMultiplier gamma i j) (w.1 - p, w.2 - p) := by sorry
