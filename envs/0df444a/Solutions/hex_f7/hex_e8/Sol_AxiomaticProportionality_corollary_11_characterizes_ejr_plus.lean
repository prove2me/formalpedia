-- Prove2me | solution 1 for AxiomaticProportionality.corollary_11_characterizes_ejr_plus
-- status  : ACCEPTED   (prove)
-- author  : @Bo Chen
-- created : 2026-12-19T14:03:15.350412+00:00
-- url     : https://prove2.me/submissions/3852ad71-77fd-44d6-92ed-d4d46440ab2c

import Definitions.hex_a8.hex_80.Def_AxiomaticProportionality_PartyList
import Definitions.hex_a6.hex_c0.Def_AxiomaticProportionality_Axioms
import Definitions.hex_a2.hex_d5.Def_AxiomaticProportionality_NaturalWitnesses

import Theorems.hex_0e.hex_2f.Thm_AxiomaticProportionality_lemma_9_witness_based_axioms
import Theorems.hex_1b.hex_c9.Thm_AxiomaticProportionality_theorem_4_refines_ejr_plus
import Theorems.hex_bb.hex_df.Thm_AxiomaticProportionality_theorem_10_witness_coarsens_ejr_plus

open AxiomaticProportionality

theorem solution (f : ProportionalityNotion) (w : WitnessFn)
    (hf : LowerQuotaExtension f) (hm : Monotonicity f) (hs : IndependenceOfApprovalSwaps f)
    (hc : CohesivenessBased f w) (hd : IndividualDiscontentment f w) :
    ∀ I : Instance, f I = EJRPlus I := by
  have hw := lemma_9_witness_based_axioms f w hc.1
  have hq : LowerQuota f := by
    intro I hI
    exact (hf I hI).subset
  have left := theorem_4_refines_ejr_plus.1 f hw.1 hm (hw.2 hc) hs hq
  have right := theorem_10_witness_coarsens_ejr_plus f w hf hc hd
  intro I
  exact Set.Subset.antisymm (left I) (right I)
