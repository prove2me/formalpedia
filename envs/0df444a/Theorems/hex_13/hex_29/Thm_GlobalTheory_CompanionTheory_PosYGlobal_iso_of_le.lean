-- Prove2me | Theorems.hex_13.hex_29.Thm_GlobalTheory_CompanionTheory_PosYGlobal_iso_of_le
-- name    : GlobalTheory.CompanionTheory.PosYGlobal.iso_of_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:43:27.329974+00:00
-- url     : https://prove2.me/theorems/13298bfb-a88a-4672-9a94-ddcadd860e07
-- title:
--   Pos YGlobal: iso of le
-- statement:
--   The Pos YGlobal construction uses the iso of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LogSizeNonneg.lean#L105-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LogSizeNonneg.lean#L105-L107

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

theorem GlobalTheory.CompanionTheory.PosYGlobal.iso_of_le {d : GL (Fin n) E} {W W' : Submodule E (Fin n → E)} (hW : IsoStab d W) (hs : Stb d W') (h : W' ≤ W) :
    IsoStab d W' := by sorry
