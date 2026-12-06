-- Prove2me | Theorems.hex_31.hex_b2.Thm_GlobalTheory_FamCont_deriv_pow_succ_mul
-- name    : GlobalTheory.FamCont.deriv_pow_succ_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T20:15:42.990316+00:00
-- url     : https://prove2.me/theorems/31b2b6b3-61e8-59b8-865f-05393d696f6a
-- title:
--   Fam Cont: deriv pow succ mul
-- statement:
--   The Fam Cont construction uses the deriv pow succ mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ChamberCoefficientContinuous.lean#L11-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ChamberCoefficientContinuous.lean#L11-L20

import Mathlib
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_e2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChamberCoefficientContinuous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GlobalTheory.Chamber Finset
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.FamCont

theorem GlobalTheory.FamCont.deriv_pow_succ_mul {g : ℝ → ℂ} (hg : Differentiable ℝ g) (m : ℕ) :
    deriv (fun t : ℝ => (t : ℂ) ^ (m + 1) * g t) =
      fun t : ℝ => (t : ℂ) ^ m * (((m : ℂ) + 1) * g t + (t : ℂ) * deriv g t) := by sorry
