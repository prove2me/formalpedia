-- Prove2me | Theorems.hex_47.hex_d2.Thm_GlobalTheory_Cont_HolValueAt_div
-- name    : GlobalTheory.Cont.HolValueAt.div
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:22:20.458387+00:00
-- url     : https://prove2.me/theorems/47d2a38b-848e-5a39-b48a-566e3cb1f0f8
-- title:
--   Hol Value At: div
-- statement:
--   The Hol Value At construction uses the div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/EventuallyEqOfIsPreconnected.lean#L533-L537
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/EventuallyEqOfIsPreconnected.lean#L533-L537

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

theorem GlobalTheory.Cont.HolValueAt.div (a : HolValueAt h s₀ c) (b : HolValueAt h' s₀ c') (h0 : c' ≠ 0) :
    HolValueAt (fun s => h s / h' s) s₀ (c / c') := by sorry
