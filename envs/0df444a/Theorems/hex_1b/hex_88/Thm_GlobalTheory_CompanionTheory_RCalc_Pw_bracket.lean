-- Prove2me | Theorems.hex_1b.hex_88.Thm_GlobalTheory_CompanionTheory_RCalc_Pw_bracket
-- name    : GlobalTheory.CompanionTheory.RCalc.Pw_bracket
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:10:02.324797+00:00
-- url     : https://prove2.me/theorems/1b887118-98ae-5921-bfda-744af11c3457
-- title:
--   RCalc: Pw bracket
-- statement:
--   The RCalc construction uses the Pw bracket property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjSingleApply.lean#L44-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjSingleApply.lean#L44-L63

import Mathlib
import Definitions.hex_15.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableAtOfSmooth
import Definitions.hex_d3.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjSingleApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RCalc
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {A : Type*} [Ring A]

theorem GlobalTheory.CompanionTheory.RCalc.Pw_bracket {T : Fin n → Fin n → A}
    (hT : ∀ a b c d, T a b * T c d - T c d * T a b = (if b = c then T a d else 0) - (if d = a then T c b else 0))
    (m : ℕ) (a b c d : Fin n) :
    T a b * Pw T m c d - Pw T m c d * T a b =
      (if b = c then Pw T m a d else 0) - (if d = a then Pw T m c b else 0) := by sorry
