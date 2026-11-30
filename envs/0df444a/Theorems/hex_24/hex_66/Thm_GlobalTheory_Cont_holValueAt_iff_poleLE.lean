-- Prove2me | Theorems.hex_24.hex_66.Thm_GlobalTheory_Cont_holValueAt_iff_poleLE
-- name    : GlobalTheory.Cont.holValueAt_iff_poleLE
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:27:25.669603+00:00
-- url     : https://prove2.me/theorems/246639d6-3483-5776-8e3b-efe2a98cc2c6
-- title:
--   Cont: hol Value At iff pole LE
-- statement:
--   The Cont construction uses the hol Value At iff pole LE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/EventuallyEqOfIsPreconnected.lean#L450-L462
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/EventuallyEqOfIsPreconnected.lean#L450-L462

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

theorem GlobalTheory.Cont.holValueAt_iff_poleLE : HolValueAt h s₀ c ↔ PoleLE h s₀ 0 ∧ ValueAt h s₀ c := by sorry
