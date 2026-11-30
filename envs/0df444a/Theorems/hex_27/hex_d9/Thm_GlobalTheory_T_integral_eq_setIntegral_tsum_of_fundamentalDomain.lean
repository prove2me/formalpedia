-- Prove2me | Theorems.hex_27.hex_d9.Thm_GlobalTheory_T_integral_eq_setIntegral_tsum_of_fundamentalDomain
-- name    : GlobalTheory.T.integral_eq_setIntegral_tsum_of_fundamentalDomain
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:27:39.909178+00:00
-- url     : https://prove2.me/theorems/27d93811-8a35-442d-8e7f-bed56911c48c
-- title:
--   T: integral eq set Integral tsum of fundamental Domain
-- statement:
--   The T construction uses the integral eq set Integral tsum of fundamental Domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnfoldIntegralFundamentalDomainStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnfoldIntegralFundamentalDomainStatement.lean#L7-L8

import Mathlib
import Definitions.hex_be.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnfoldIntegralFundamentalDomain
import Mathlib
import Definitions.hex_cd.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnfoldIntegralFundamentalDomainStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.integral_eq_setIntegral_tsum_of_fundamentalDomain : ∀ (G : Type) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (Γ : AddSubgroup G) [Countable Γ] (μ : Measure G), μ.IsAddLeftInvariant → ∀ 𝓕 : Set G, IsAddFundamentalDomain Γ 𝓕 μ → ∀ c g : G → ℂ, Integrable c μ → Continuous g → (∃ B : ℝ, ∀ w, ‖g w‖ ≤ B) → ∫ w, c w * g w ∂μ = ∫ w in 𝓕, ∑' γ : Γ, c ((γ : G) + w) * g ((γ : G) + w) ∂μ := by sorry
