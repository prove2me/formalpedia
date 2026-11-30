-- Prove2me | Theorems.hex_29.hex_e2.Thm_GlobalTheory_Cont_IsExtAt_coeffAt_iff
-- name    : GlobalTheory.Cont.IsExtAt.coeffAt_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:27:35.877931+00:00
-- url     : https://prove2.me/theorems/29e221eb-43a4-476d-b175-6f4d114eb153
-- title:
--   Is Ext At: coeff At iff
-- statement:
--   The Is Ext At construction uses the coeff At iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/EventuallyEqOfIsPreconnected.lean#L371-L376
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/EventuallyEqOfIsPreconnected.lean#L371-L376

import Mathlib
import Definitions.hex_27.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentConstEqOfTendsto
import Definitions.hex_d0.hex_25.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyEqOfIsPreconnected
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cont
open Filter Topology Set GlobalTheory.ThetaInner
variable {σ τ : ℝ} {U U' : Set ℂ} {h h' H H' : ℂ → ℂ} {s s₀ c c' : ℂ} {n : ℤ} {k : ℕ}

theorem GlobalTheory.Cont.IsExtAt.coeffAt_iff (a : IsExtAt h s₀ H) : CoeffAt h s₀ n c ↔ LaurentCoeff H s₀ n c := by sorry
