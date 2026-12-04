-- Prove2me | Theorems.hex_1b.hex_fd.Thm_GlobalTheory_T_coeff_subst_leading_of_agree_degree_one
-- name    : GlobalTheory.T.coeff_subst_leading_of_agree_degree_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:45:02.246987+00:00
-- url     : https://prove2.me/theorems/1bfdd1ef-39e1-5506-8406-38e31a6513f2
-- title:
--   T: coeff subst leading of agree degree one
-- statement:
--   The T construction uses the coeff subst leading of agree degree one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffSubstLeadingOfAgreeDegreeOneStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffSubstLeadingOfAgreeDegreeOneStatement.lean#L8-L9

import Mathlib
import Definitions.hex_c7.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffSubstLeadingOfAgreeDegreeOne
import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_ab.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffSubstLeadingOfAgreeDegreeOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.coeff_subst_leading_of_agree_degree_one : ∀ (R : Type) [CommRing R] (σ τ : Type) [Finite σ] (u v : σ → MvPowerSeries τ R) (N : ℕ) (f : MvPowerSeries σ R), (∀ i, constantCoeff (u i) = 0) → (∀ i, constantCoeff (v i) = 0) → (∀ i (γ : τ →₀ ℕ), γ.degree = 1 → coeff γ (u i) = coeff γ (v i)) → (∀ α : σ →₀ ℕ, α.degree < N → coeff α f = 0) → ∀ γ : τ →₀ ℕ, (γ.degree < N → coeff γ (subst u f) = 0) ∧ (γ.degree ≤ N → coeff γ (subst u f) = coeff γ (subst v f)) := by sorry
