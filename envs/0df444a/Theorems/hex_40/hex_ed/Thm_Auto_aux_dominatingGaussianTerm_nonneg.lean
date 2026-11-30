-- Prove2me | Theorems.hex_40.hex_ed.Thm_Auto_aux_dominatingGaussianTerm_nonneg
-- name    : Auto.aux_dominatingGaussianTerm_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:35:42.410941+00:00
-- url     : https://prove2.me/theorems/40ed8e88-a8ff-55d3-b5b8-ea7f21be6217
-- title:
--   Auto: aux dominating Gaussian Term nonneg
-- statement:
--   This auxiliary positivity fact verifies that every Gaussian term in the displayed
--   dominating series is nonnegative.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L618-L625
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L618-L625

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

theorem Auto.aux_dominatingGaussianTerm_nonneg (p : SequencePair)
    (hp : ∀ r : Fin 2, SpacedSequence (p r)) (u : Fin 2) (j : ℤ)
    (v : RealPlane) :
    0 ≤ aux_dominatingGaussianTerm p u j v := by sorry
