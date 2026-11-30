-- Prove2me | Theorems.hex_1c.hex_3d.Thm_GlobalTheory_CompanionTheory_PosYGlobal_stb_ex
-- name    : GlobalTheory.CompanionTheory.PosYGlobal.stb_ex
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T15:46:58.831077+00:00
-- url     : https://prove2.me/theorems/1c3da488-07da-55bb-b3ed-aaa8a837d357
-- title:
--   Pos YGlobal: stb ex
-- statement:
--   The Pos YGlobal construction uses the stb ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LogSizeNonneg.lean#L55-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LogSizeNonneg.lean#L55-L59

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

theorem GlobalTheory.CompanionTheory.PosYGlobal.stb_ex {d : GL (Fin n) E} {W : Submodule E (Fin n → E)} (h : Stb d W) {x : Fin n → E} (hx : x ∈ W) :
    ∃ y ∈ W, (nrm d).val *ᵥ y = x := by sorry
