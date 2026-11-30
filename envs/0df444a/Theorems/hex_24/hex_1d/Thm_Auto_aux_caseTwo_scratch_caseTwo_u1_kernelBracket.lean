-- Prove2me | Theorems.hex_24.hex_1d.Thm_Auto_aux_caseTwo_scratch_caseTwo_u1_kernelBracket
-- name    : Auto.aux_caseTwo.scratch_caseTwo_u1_kernelBracket
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:16:51.884797+00:00
-- url     : https://prove2.me/theorems/241d9c06-a649-5f62-888b-586159aaa23c
-- title:
--   aux case Two: scratch case Two u1 kernel Bracket
-- statement:
--   The aux case Two construction uses the scratch case Two u1 kernel Bracket property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L9807-L9871
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L9807-L9871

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

theorem Auto.aux_caseTwo.scratch_caseTwo_u1_kernelBracket
    (q : SequencePair × Fin 2) (j : ℤ) (w0 w1 lam : ℝ)
    (hqu : q.2 = 1) (ht0 : 0 < q.1 0 j) (ht1 : 0 < q.1 1 j)
    (hlam : 0 < lam) (hscale : Real.sqrt 2 * lam ≤ q.1 0 j) :
    (∫ p : ℝ, scaledBracketBump 2 lam p *
      aux_kernelBracketProduct q j (w0 - w1 - p, w0 + w1 - p)) ≤
      4 * C_twoBumpEstimate 2 2 *
        scaledBracketBump 2 (q.1 0 j)
          (W q.2 (w0 - w1, w0 + w1)).1 *
        scaledBracketBump 2 (q.1 1 j)
          (W q.2 (w0 - w1, w0 + w1)).2 := by sorry
