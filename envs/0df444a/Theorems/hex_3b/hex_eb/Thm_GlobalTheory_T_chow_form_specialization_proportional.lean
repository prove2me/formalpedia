-- Prove2me | Theorems.hex_3b.hex_eb.Thm_GlobalTheory_T_chow_form_specialization_proportional
-- name    : GlobalTheory.T.chow_form_specialization_proportional
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:21:01.111695+00:00
-- url     : https://prove2.me/theorems/3beb20f8-e1ed-560f-a54f-767bba78d2c6
-- title:
--   T: chow form specialization proportional
-- statement:
--   The T construction uses the chow form specialization proportional property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ChowFormSpecializationProportionalStatement.lean#L9-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ChowFormSpecializationProportionalStatement.lean#L9-L16

import Mathlib
import Definitions.hex_02.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChowFormSpecializationProportional
import Definitions.hex_3c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsScaleStable
import Definitions.hex_44.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChowFormSpecializationProportionalStatement
import Theorems.hex_2a.hex_1c.Thm_GlobalTheory_CompanionTheory_Relay_chow_form_specialization_proportional

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial Matrix GlobalTheory.CompanionTheory.Ar.Short.Crofton
open scoped ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.chow_form_specialization_proportional : ∀ (n e δ : ℕ) (W : Ideal (MvPolynomial (Fin n) ℂ)) (g : MvPolynomial (Fin (e + 1) × Fin n) ℂ)
  (v : Fin e × Fin n → ℂ) (P : Finset (Fin n → ℂ)) (u₀ : Fin n → ℂ),
  IsChowForm W (e + 1) g → IsMultiHomog δ g →
  (∀ x ∈ P, x ≠ 0 ∧ (∀ q ∈ W, eval x q = 0) ∧ ∀ i, ∑ j, v (i, j) * x j = 0) →
  (∀ x ∈ P, ∀ x' ∈ P, ∀ t : ℂ, x' = t • x → x' = x) →
  P.card = δ → eval (consGroup u₀ v) g ≠ 0 →
    ∃ c : ℂ, c ≠ 0 ∧ ∀ u : Fin n → ℂ, eval (consGroup u v) g = c * ∏ x ∈ P, ∑ j, u j * x j := by sorry
