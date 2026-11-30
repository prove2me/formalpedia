-- Prove2me | Theorems.hex_28.hex_28.Thm_GlobalTheory_Cont_IsExtAt_comp_add
-- name    : GlobalTheory.Cont.IsExtAt.comp_add
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:21:52.28183+00:00
-- url     : https://prove2.me/theorems/2828f047-4f35-55aa-aff8-7b59930caeec
-- title:
--   Is Ext At: comp add
-- statement:
--   The Is Ext At construction uses the comp add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/EventuallyEqOfIsPreconnected.lean#L285-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/EventuallyEqOfIsPreconnected.lean#L285-L290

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
open GlobalTheory.Cont.IsExtAt

theorem GlobalTheory.Cont.IsExtAt.comp_add {z : ℂ} (a : IsExtAt h (s₀ + z) H) : IsExtAt (fun s => h (s + z)) s₀ fun s => H (s + z) := by sorry
