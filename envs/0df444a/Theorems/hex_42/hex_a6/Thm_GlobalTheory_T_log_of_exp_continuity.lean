-- Prove2me | Theorems.hex_42.hex_a6.Thm_GlobalTheory_T_log_of_exp_continuity
-- name    : GlobalTheory.T.log_of_exp_continuity
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:29:48.921668+00:00
-- url     : https://prove2.me/theorems/42a6a36a-c7ef-42b2-97b3-e9986672110d
-- title:
--   T: log of exp continuity
-- statement:
--   The T construction uses the log of exp continuity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogOfExpContinuityStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogOfExpContinuityStatement.lean#L5-L6

import Mathlib
import Definitions.hex_c5.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogOfExpContinuity
import Definitions.hex_bd.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogOfExpContinuityStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.log_of_exp_continuity : ∀ (B : Type) [TopologicalSpace B] (b₀ : B) (V : Set B) (a : B × ℝ → ℂ), V ∈ nhds b₀ → ContinuousOn (fun q => Complex.exp (a q)) (V ×ˢ Set.Icc (0 : ℝ) 1) → (∀ b ∈ V, ContinuousOn (fun x : ℝ => a (b, x)) (Set.Icc 0 1)) → ContinuousAt (fun b => a (b, 1) - a (b, 0)) b₀ := by sorry
