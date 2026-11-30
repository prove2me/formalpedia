-- Prove2me | Theorems.hex_17.hex_58.Thm_GlobalTheory_Cont_IsMerExt_subset_contDom
-- name    : GlobalTheory.Cont.IsMerExt.subset_contDom
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:21:26.277545+00:00
-- url     : https://prove2.me/theorems/17586dd8-175c-50fe-a244-3cc9eaad8d92
-- title:
--   Is Mer Ext: subset cont Dom
-- statement:
--   The Is Mer Ext construction uses the subset cont Dom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/EventuallyEqOfIsPreconnected.lean#L568-L568
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/EventuallyEqOfIsPreconnected.lean#L568-L568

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

theorem GlobalTheory.Cont.IsMerExt.subset_contDom (a : IsMerExt h U H) : U ⊆ contDom h := by sorry
