-- Prove2me | Theorems.hex_03.hex_92.Thm_GlobalTheory_Cont_IsRightDomain_preimage_add
-- name    : GlobalTheory.Cont.IsRightDomain.preimage_add
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:35:09.862006+00:00
-- url     : https://prove2.me/theorems/0392c3e0-8717-5c01-a272-150355ef5a86
-- title:
--   Is Right Domain: preimage add
-- statement:
--   The Is Right Domain construction uses the preimage add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/EventuallyEqOfIsPreconnected.lean#L46-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/EventuallyEqOfIsPreconnected.lean#L46-L55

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

theorem GlobalTheory.Cont.IsRightDomain.preimage_add (a : IsRightDomain U) (z : ℂ) : IsRightDomain ((· + z) ⁻¹' U) := by sorry
