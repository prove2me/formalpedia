-- Prove2me | Theorems.hex_04.hex_05.Thm_P2M_GlobalTheory_CompanionTheory_SplitTwo_q__conjAd_761783dda56f
-- name    : P2M_GlobalTheory_CompanionTheory_SplitTwo_q__conjAd_761783dda56f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:11:57.64807+00:00
-- url     : https://prove2.me/theorems/0405c58f-560c-54a6-a793-53c8dcbaf74a
-- title:
--   P2 M Global Theory Companion Theory Split Two q  conj Ad 761783dda56f: P2 M Global Theory Companion Theory Split Two q  conj Ad 761783dda56f
-- statement:
--   The P2 M Global Theory Companion Theory Split Two q  conj Ad 761783dda56f construction uses the P2 M Global Theory Companion Theory Split Two q  conj Ad 761783dda56f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/T2SpaceFiniteAdeleRingCmField.lean#L237-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/T2SpaceFiniteAdeleRingCmField.lean#L237-L239

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_47.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_T2SpaceFiniteAdeleRingCmField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitTwo
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable (v₁ v₂ : InfinitePlace E)
variable {v₁ v₂}

theorem P2M_GlobalTheory_CompanionTheory_SplitTwo_q__conjAd_761783dda56f (h : v₁ ≠ v₂) (x : Ad E) :
    q₃ (qAd h) (conjAd E x) = conjRest v₁ v₂ (q₃ (qAd h) x) := by sorry

alias «GlobalTheory».«CompanionTheory».«SplitTwo».«q₃_conjAd» := P2M_GlobalTheory_CompanionTheory_SplitTwo_q__conjAd_761783dda56f
