-- Prove2me | Theorems.hex_1e.hex_2e.Thm_GlobalTheory_T_affine_change_fundamentalDomain_mean_periodic
-- name    : GlobalTheory.T.affine_change_fundamentalDomain_mean_periodic
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:11:14.408129+00:00
-- url     : https://prove2.me/theorems/1e2ef4f2-9b73-4e8a-9c99-1582ff7f99f7
-- title:
--   T: affine change fundamental Domain mean periodic
-- statement:
--   The T construction uses the affine change fundamental Domain mean periodic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AffineChangeFundamentalDomainMeanPeriodicStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AffineChangeFundamentalDomainMeanPeriodicStatement.lean#L6-L7

import Mathlib
import Definitions.hex_47.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AffineChangeFundamentalDomainMeanPeriodic
import Mathlib
import Definitions.hex_6a.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AffineChangeFundamentalDomainMeanPeriodicStatement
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

theorem GlobalTheory.T.affine_change_fundamentalDomain_mean_periodic : ∀ (g : ℕ) (Λ' Λ₁ : AddSubgroup (Fin g → ℂ)) (Fd' : Set (Fin g → ℂ)) (L : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)) (c : Fin g → ℂ) (f : (Fin g → ℂ) → ℝ), Countable Λ' → (∀ z, L z ∈ Λ' ↔ z ∈ Λ₁) → IsAddFundamentalDomain Λ' Fd' volume → (∀ a ∈ Λ', ∀ z, f (z + a) = f z) → (∫ z in Fd', f z) / (volume Fd').toReal = 1 → IsAddFundamentalDomain Λ₁ ((fun z => L z + c) ⁻¹' Fd') volume ∧ (∫ z in (fun z => L z + c) ⁻¹' Fd', f (L z + c)) / (volume ((fun z => L z + c) ⁻¹' Fd')).toReal = 1 := by sorry
