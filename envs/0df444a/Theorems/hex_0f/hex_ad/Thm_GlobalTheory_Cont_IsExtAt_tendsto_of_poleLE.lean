-- Prove2me | Theorems.hex_0f.hex_ad.Thm_GlobalTheory_Cont_IsExtAt_tendsto_of_poleLE
-- name    : GlobalTheory.Cont.IsExtAt.tendsto_of_poleLE
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:33:14.563061+00:00
-- url     : https://prove2.me/theorems/0fadf9e6-1a34-4891-a84b-013008ab4d8b
-- title:
--   Is Ext At: tendsto of pole LE
-- statement:
--   The Is Ext At construction uses the tendsto of pole LE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/EventuallyEqOfIsPreconnected.lean#L424-L430
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/EventuallyEqOfIsPreconnected.lean#L424-L430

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

theorem GlobalTheory.Cont.IsExtAt.tendsto_of_poleLE (a : IsExtAt h s₀ H) (b : PoleLE h s₀ k) (e : CoeffAt h s₀ (-k) c) :
    Tendsto (fun s => (s - s₀) ^ k * H s) (𝓝[≠] s₀) (𝓝 c) := by sorry
