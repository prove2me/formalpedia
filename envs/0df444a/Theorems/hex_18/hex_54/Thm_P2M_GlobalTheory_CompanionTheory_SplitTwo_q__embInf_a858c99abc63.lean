-- Prove2me | Theorems.hex_18.hex_54.Thm_P2M_GlobalTheory_CompanionTheory_SplitTwo_q__embInf_a858c99abc63
-- name    : P2M_GlobalTheory_CompanionTheory_SplitTwo_q__embInf_a858c99abc63
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:22:59.723258+00:00
-- url     : https://prove2.me/theorems/185474b0-c145-43ae-8760-fcb9dbdf7274
-- title:
--   P2 M Global Theory Companion Theory Split Two q  emb Inf a858c99abc63: P2 M Global Theory Companion Theory Split Two q  emb Inf a858c99abc63
-- statement:
--   The P2 M Global Theory Companion Theory Split Two q  emb Inf a858c99abc63 construction uses the P2 M Global Theory Companion Theory Split Two q  emb Inf a858c99abc63 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/T2SpaceFiniteAdeleRingCmField.lean#L280-L301
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/T2SpaceFiniteAdeleRingCmField.lean#L280-L301

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_47.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_T2SpaceFiniteAdeleRingCmField
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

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
open Classical

theorem P2M_GlobalTheory_CompanionTheory_SplitTwo_q__embInf_a858c99abc63 (h : v₁ ≠ v₂) {v : InfinitePlace E} (hv : v = v₁ ∨ v = v₂) (y : GL (Fin n) ℂ) :
    GeneralLinearGroup.map (q₃ (qAd h)) (embInf n v y) = 1 := by sorry

alias «GlobalTheory».«CompanionTheory».«SplitTwo».«q₃_embInf» := P2M_GlobalTheory_CompanionTheory_SplitTwo_q__embInf_a858c99abc63
