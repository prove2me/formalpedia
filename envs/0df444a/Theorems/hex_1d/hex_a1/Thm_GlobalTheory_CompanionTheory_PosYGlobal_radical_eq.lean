-- Prove2me | Theorems.hex_1d.hex_a1.Thm_GlobalTheory_CompanionTheory_PosYGlobal_radical_eq
-- name    : GlobalTheory.CompanionTheory.PosYGlobal.radical_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:08:36.091188+00:00
-- url     : https://prove2.me/theorems/1da11932-2d79-5142-98b3-d1d5df03bfea
-- title:
--   Pos YGlobal: radical eq
-- statement:
--   The Pos YGlobal construction uses the radical eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LogSizeNonneg.lean#L152-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LogSizeNonneg.lean#L152-L246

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
variable {d : GL (Fin n) E} {m : ℕ} {Wof : (Fin m → SignType) → Submodule E (Fin n → E)}

theorem GlobalTheory.CompanionTheory.PosYGlobal.radical_eq (hiso : ∀ e, IsoStab d (Wof e)) (hu : ∀ W, IsoStab d W → ∃! e, Wof e = W)
    (hmeet : ∀ e e', Wof (sMeet e e') = Wof e ⊓ Wof e') (hmono : ∀ e e', SLe e e' → Wof e ≤ Wof e')
    (e e' : Fin m → SignType) :
    (Wof e ⊔ Wof e') ⊓ perpD (conjE E) d (Wof e ⊔ Wof e') = Wof (sJoin e e') := by sorry
