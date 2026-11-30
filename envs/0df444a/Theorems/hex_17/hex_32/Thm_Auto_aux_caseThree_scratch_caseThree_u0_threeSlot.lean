-- Prove2me | Theorems.hex_17.hex_32.Thm_Auto_aux_caseThree_scratch_caseThree_u0_threeSlot
-- name    : Auto.aux_caseThree.scratch_caseThree_u0_threeSlot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:28:19.797874+00:00
-- url     : https://prove2.me/theorems/17324fd7-ada7-525f-97eb-a5ff117cd047
-- title:
--   aux case Three: scratch case Three u0 three Slot
-- statement:
--   The aux case Three construction uses the scratch case Three u0 three Slot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L12085-L12156
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L12085-L12156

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

theorem Auto.aux_caseThree.scratch_caseThree_u0_threeSlot (q : SequencePair × Fin 2) (j : ℤ)
    (v : RealPlane) (lam : ℝ) (hqu : q.2 = 0)
    (hq₀ : SpacedSequence (q.1 0)) (hq₁ : SpacedSequence (q.1 1))
    (hlam : 0 < lam) :
    (∫ p : ℝ, scaledBracketBump 2 lam p *
      aux_kernelBracketProduct q j (v.1 - p, v.2 - p)) ≤
      9 * C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2 *
        (scaledBracketBump 2 (q.1 0 j) v.1 *
            scaledBracketBump 2 (max lam (q.1 1 j)) v.2 +
          scaledBracketBump 2 lam v.1 *
            scaledBracketBump 2 (max (q.1 0 j) (q.1 1 j)) v.2 +
          scaledBracketBump 2 lam (W 1 v).1 *
            scaledBracketBump 2 (max (q.1 0 j) (q.1 1 j)) (W 1 v).2) := by sorry
