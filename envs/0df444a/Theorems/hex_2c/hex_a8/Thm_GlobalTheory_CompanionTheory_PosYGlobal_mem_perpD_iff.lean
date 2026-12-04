-- Prove2me | Theorems.hex_2c.hex_a8.Thm_GlobalTheory_CompanionTheory_PosYGlobal_mem_perpD_iff
-- name    : GlobalTheory.CompanionTheory.PosYGlobal.mem_perpD_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T08:01:07.341236+00:00
-- url     : https://prove2.me/theorems/2ca88ffe-3f19-506e-b767-7bfb0b124827
-- title:
--   Pos YGlobal: mem perp D iff
-- statement:
--   The Pos YGlobal construction uses the mem perp D iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LogSizeNonneg.lean#L19-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LogSizeNonneg.lean#L19-L29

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

theorem GlobalTheory.CompanionTheory.PosYGlobal.mem_perpD_iff (d : GL (Fin n) E) (W : Submodule E (Fin n → E)) (v : Fin n → E) :
    v ∈ perpD (conjE E) d W ↔ ∀ x ∈ W, bform d x v = 0 := by sorry
