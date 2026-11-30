-- Prove2me | Theorems.hex_10.hex_bc.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwo_kernel_continuous
-- name    : Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwo_kernel_continuous
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:08:33.702246+00:00
-- url     : https://prove2.me/theorems/10bc6843-d9e2-5520-95d4-ba0732b3944b
-- title:
--   Scratch Case2 Cohesive: scratch case Two kernel continuous
-- statement:
--   The Scratch Case2 Cohesive construction uses the scratch case Two kernel continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L10853-L10909
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L10853-L10909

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

theorem Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwo_kernel_continuous
    (q : SequencePair × Fin 2) (j : ℤ) (w0 w1 : ℝ) :
    Continuous (fun p : ℝ =>
      aux_kernelBracketProduct q j (w0 - w1 - p, w0 + w1 - p)) := by sorry
