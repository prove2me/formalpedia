-- Prove2me | Theorems.hex_23.hex_0a.Thm_Auto_aux_caseThree_scratch_caseThree_u1_kernelSlot
-- name    : Auto.aux_caseThree.scratch_caseThree_u1_kernelSlot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:31:29.626134+00:00
-- url     : https://prove2.me/theorems/230adfc9-6adf-569e-84fa-278c667f1f14
-- title:
--   aux case Three: scratch case Three u1 kernel Slot
-- statement:
--   The aux case Three construction uses the scratch case Three u1 kernel Slot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L12323-L12389
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L12323-L12389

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

theorem Auto.aux_caseThree.scratch_caseThree_u1_kernelSlot (q : SequencePair × Fin 2) (j : ℤ)
    (v : RealPlane) (lam : ℝ) (hqu : q.2 = 1)
    (hq₀ : SpacedSequence (q.1 0)) (hq₁ : SpacedSequence (q.1 1))
    (hlam : 0 < lam) :
    (∫ p : ℝ, scaledBracketBump 2 lam p *
      aux_kernelBracketProduct q j (v.1 - p, v.2 - p)) ≤
      2 * C_twoBumpEstimate 2 2 *
        scaledBracketBump 2 (max lam (q.1 0 j)) (W 1 v).1 *
        scaledBracketBump 2 (q.1 1 j) (W 1 v).2 := by sorry
