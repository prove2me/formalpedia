-- Prove2me | Theorems.hex_0d.hex_29.Thm_P2M_GlobalTheory_CompanionTheory_LTPer_exists_monic_eval__of_span_8b66a0557085
-- name    : P2M_GlobalTheory_CompanionTheory_LTPer_exists_monic_eval__of_span_8b66a0557085
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:00:25.527485+00:00
-- url     : https://prove2.me/theorems/0d29f4ad-e5f2-52c1-9019-20b708650d60
-- title:
--   P2 M Global Theory Companion Theory LTPer exists monic eval  of span 8b66a0557085: P2 M Global Theory Companion Theory LTPer exists monic eval  of span 8b66a0557085
-- statement:
--   The P2 M Global Theory Companion Theory LTPer exists monic eval  of span 8b66a0557085 construction uses the P2 M Global Theory Companion Theory LTPer exists monic eval  of span 8b66a0557085 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TchNeMulOfPowEq.lean#L10-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TchNeMulOfPowEq.lean#L10-L26

import Mathlib
import Definitions.hex_2e.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WBMemLatS
import Definitions.hex_ab.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TchNeMulOfPowEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.CompanionTheory.LTHodge GlobalTheory.CompanionTheory.LTPer
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LTPer

theorem P2M_GlobalTheory_CompanionTheory_LTPer_exists_monic_eval__of_span_8b66a0557085 {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (S : Subring B)
    (T : Finset B) (hW : ∀ a, f a ∈ S) (hT : ∀ t ∈ T, t ∈ S)
    (hS : ∀ s ∈ S, ∃ a : B → A, s = ∑ t ∈ T, t * f (a t)) (e : B) (he : e ∈ S) :
    ∃ P : Polynomial A, P.Monic ∧ P.eval₂ f e = 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«LTPer».«exists_monic_eval₂_of_span» := P2M_GlobalTheory_CompanionTheory_LTPer_exists_monic_eval__of_span_8b66a0557085
