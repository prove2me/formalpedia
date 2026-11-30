-- Prove2me | Theorems.hex_2e.hex_f6.Thm_GlobalTheory_CompanionTheory_RCalc_Tc_bracket
-- name    : GlobalTheory.CompanionTheory.RCalc.Tc_bracket
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:27:26.766052+00:00
-- url     : https://prove2.me/theorems/2ef69e61-0dc2-4a5d-ad10-f86ec376c79d
-- title:
--   RCalc: Tc bracket
-- statement:
--   The RCalc construction uses the Tc bracket property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjSingleApply.lean#L144-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjSingleApply.lean#L144-L156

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
variable {A : Type*} [Ring A] [Algebra ℂ A]
variable {D : Mat n →+ A}

theorem GlobalTheory.CompanionTheory.RCalc.Tc_bracket (hb : ∀ X Y, D X * D Y - D Y * D X = D (X * Y - Y * X)) (s : Bool) (a b c d : Fin n) :
    Tc D s a b * Tc D s c d - Tc D s c d * Tc D s a b =
      (if b = c then Tc D s a d else 0) - (if d = a then Tc D s c b else 0) := by sorry
