-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Multisegment.inShW_of_wd_cosocle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T01:33:14.626762+00:00
-- url     : https://prove2.me/submissions/284220b0-d157-46c5-bbab-7cdba452edb9

import Mathlib
import Definitions.hex_46.hex_3b.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyInterleaving_LInjective
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_84.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsMultisegments_3817ea712472a9cc
import Definitions.hex_8b.hex_b1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsExhaustionGL_80d5d41743c10de7
import Definitions.hex_c3.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedFormsMutualShuffleEqStatement
import Definitions.hex_44.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentProductWordInShuffleStatement
import Definitions.hex_25.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WordOccursOfSubquotientStatement
import Definitions.hex_01.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedWordLettersCuspidalStatement
import Definitions.hex_0e.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LanglandsRepOrderedWordOccursStatement
import Definitions.hex_03.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LanglandsInjectiveOfSocle
import Theorems.hex_9e.hex_93.Thm_GlobalTheory_LocGL_IsCosocle_isSubquotient
import Theorems.hex_a1.hex_f7.Thm_GlobalTheory_LocGL_IsSocle_isSubquotient
import Theorems.hex_dd.hex_67.Thm_GlobalTheory_LocGL_isSmooth_prodIrr
import Theorems.hex_8d.hex_fa.Thm_GlobalTheory_T_ordered_word_letters_cuspidal
import Theorems.hex_9f.hex_4e.Thm_GlobalTheory_T_segment_product_word_in_shuffle
import Theorems.hex_b4.hex_11.Thm_GlobalTheory_T_word_occurs_of_subquotient


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.M
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Multisegment
namespace GlobalTheory.CompanionTheory.Multisegment
theorem _root_.solution {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (hA : GlobalTheory.Published.IrreducibleAdmissibleGL) (hSeg : LSegJacquet k)
    {𝔫 : Multiset (Segment k)} {N h h' : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ (GL (Fin N) k) V} (Δ : Fin h → Segment k) (Γ : Fin h' → Segment k)
    (v : Fin h' → IrrGL k) (hd : ∑ a, (v a).1 = N) (hΓ : IsOrderedForm Γ 𝔫)
    (hv : ∀ i, IsLSeg (Γ i) (v i).rep) (hc : IsCosocle π (prodIrr v hd)) (hw : Wd π (wtW Δ)) :
    InShW 𝔫 (wtW Δ) := by
  have h1 : Wd (prodIrr v hd) (wtW Δ) :=
    GlobalTheory.T.word_occurs_of_subquotient (prodIrr v hd) π (isSmooth_prodIrr v hd) hc.isSubquotient _ hw
  have h2 := GlobalTheory.T.segment_product_word_in_shuffle hA hSeg v hd Γ hv (wtW Δ) (GlobalTheory.T.ordered_word_letters_cuspidal Δ) h1
  rwa [hΓ.1] at h2
end GlobalTheory.CompanionTheory.Multisegment
