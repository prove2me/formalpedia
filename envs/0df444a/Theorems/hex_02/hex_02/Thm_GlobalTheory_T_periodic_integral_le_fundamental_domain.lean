-- Prove2me | Theorems.hex_02.hex_02.Thm_GlobalTheory_T_periodic_integral_le_fundamental_domain
-- name    : GlobalTheory.T.periodic_integral_le_fundamental_domain
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:33:33.254+00:00
-- url     : https://prove2.me/theorems/02021bbf-68ac-48e3-a42d-439c6fa5b1f0
-- title:
--   T: periodic integral le fundamental domain
-- statement:
--   The T construction uses the periodic integral le fundamental domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodicIntegralLeFundamentalDomainStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodicIntegralLeFundamentalDomainStatement.lean#L7-L8

import Mathlib
import Definitions.hex_80.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicIntegralLeFundamentalDomain
import Mathlib
import Definitions.hex_3e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicIntegralLeFundamentalDomainStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ComplexOrder
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.periodic_integral_le_fundamental_domain : ∀ (g : ℕ) (Λ : Submodule ℤ (Fin g → ℂ)) [DiscreteTopology Λ] (F : (Fin g → ℂ) → ℝ) (Fd U : Set (Fin g → ℂ)), Continuous F → (∀ (l : Λ) z, F (z + l) = F z) → IsAddFundamentalDomain Λ Fd volume → MeasurableSet U → (∀ u ∈ U, ∀ v ∈ U, u - v ∈ Λ → u = v) → ∫⁻ w in U, ENNReal.ofReal (F w) ≤ ∫⁻ z in Fd, ENNReal.ofReal (F z) := by sorry
