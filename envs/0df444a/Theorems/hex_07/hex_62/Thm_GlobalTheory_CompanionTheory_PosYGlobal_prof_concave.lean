-- Prove2me | Theorems.hex_07.hex_62.Thm_GlobalTheory_CompanionTheory_PosYGlobal_prof_concave
-- name    : GlobalTheory.CompanionTheory.PosYGlobal.prof_concave
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:08:31.364549+00:00
-- url     : https://prove2.me/theorems/07628c21-60c5-58c8-9b3b-e40dc4b17b60
-- title:
--   Pos YGlobal: prof concave
-- statement:
--   The Pos YGlobal construction uses the prof concave property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LogSizeNonneg.lean#L261-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LogSizeNonneg.lean#L261-L271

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

theorem GlobalTheory.CompanionTheory.PosYGlobal.prof_concave (n : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) {a w w' s : ℕ} (h : w + w' = s + a) (h1 : a ≤ w) (h2 : a ≤ w') :
    prof n τ a + prof n τ s ≤ prof n τ w + prof n τ w' := by sorry
