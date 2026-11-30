-- Prove2me | Theorems.hex_0d.hex_60.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwo_weighted_kernel_integrable
-- name    : Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwo_weighted_kernel_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:20:52.142663+00:00
-- url     : https://prove2.me/theorems/0d6012c1-5d85-537a-821a-d9a082281313
-- title:
--   Scratch Case2 Cohesive: scratch case Two weighted kernel integrable
-- statement:
--   The weighted bracket product needed by both Case 2 occurrence bounds is integrable.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L10725-L10851
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L10725-L10851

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

theorem Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwo_weighted_kernel_integrable
    (q : SequencePair × Fin 2) (j : ℤ) (w0 w1 lam : ℝ)
    (hq0 : SpacedSequence (q.1 0)) (hq1 : SpacedSequence (q.1 1))
    (hlam : 0 < lam) :
    Integrable (fun p : ℝ => scaledBracketBump 2 lam p *
      aux_kernelBracketProduct q j (w0 - w1 - p, w0 + w1 - p)) := by sorry
