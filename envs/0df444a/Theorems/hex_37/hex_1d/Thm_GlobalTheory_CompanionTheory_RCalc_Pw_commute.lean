-- Prove2me | Theorems.hex_37.hex_1d.Thm_GlobalTheory_CompanionTheory_RCalc_Pw_commute
-- name    : GlobalTheory.CompanionTheory.RCalc.Pw_commute
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:22:13.806965+00:00
-- url     : https://prove2.me/theorems/371da6d9-d458-5ac5-9029-343ea9cb5cbe
-- title:
--   RCalc: Pw commute
-- statement:
--   The RCalc construction uses the Pw commute property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjSingleApply.lean#L33-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjSingleApply.lean#L33-L42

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

theorem GlobalTheory.CompanionTheory.RCalc.Pw_commute {T : Fin n → Fin n → A} {u : A} (h : ∀ a b, Commute u (T a b)) (m : ℕ) (a b : Fin n) :
    Commute u (Pw T m a b) := by sorry
