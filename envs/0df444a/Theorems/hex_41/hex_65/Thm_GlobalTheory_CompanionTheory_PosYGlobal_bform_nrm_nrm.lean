-- Prove2me | Theorems.hex_41.hex_65.Thm_GlobalTheory_CompanionTheory_PosYGlobal_bform_nrm_nrm
-- name    : GlobalTheory.CompanionTheory.PosYGlobal.bform_nrm_nrm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:08:11.539887+00:00
-- url     : https://prove2.me/theorems/4165d0c4-7669-578a-8670-47af3b16f54f
-- title:
--   Pos YGlobal: bform nrm nrm
-- statement:
--   The Pos YGlobal construction uses the bform nrm nrm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LogSizeNonneg.lean#L44-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LogSizeNonneg.lean#L44-L46

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_d2.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LogSizeNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PosYGlobal
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.CompanionTheory.PosYGlobal.bform_nrm_nrm (d : GL (Fin n) E) (x v : Fin n → E) :
    bform d ((nrm d).val *ᵥ x) ((nrm d).val *ᵥ v) = bform d x v := by sorry
