-- Prove2me | Theorems.hex_16.hex_1f.Thm_GlobalTheory_T_translate_finite_dim_matrix_coefficient
-- name    : GlobalTheory.T.translate_finite_dim_matrix_coefficient
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:39:02.273775+00:00
-- url     : https://prove2.me/theorems/161f294f-2c15-426c-bf25-321baa6d4c93
-- title:
--   T: translate finite dim matrix coefficient
-- statement:
--   The T construction uses the translate finite dim matrix coefficient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranslateFiniteDimMatrixCoefficientStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranslateFiniteDimMatrixCoefficientStatement.lean#L6-L7

import Mathlib
import Definitions.hex_9a.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslateFiniteDimMatrixCoefficient
import Mathlib
import Definitions.hex_a7.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslateFiniteDimMatrixCoefficientStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.translate_finite_dim_matrix_coefficient : ∀ (G : Type) [CommGroup G] [TopologicalSpace G] (H : Set G) (Fn : G → ℂ), (∀ s : G, Continuous fun t : G => t * s) → Continuous Fn → (∀ γ ∈ H, ∀ t, Fn (γ * t) = Fn t) → FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun s : G => fun t => Fn (t * s))) → ∃ (d : ℕ) (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (a : Fin d → Fin d → ℂ), (∀ γ ∈ H, ρ γ = 1) ∧ (∀ i j, Continuous fun s => ρ s i j) ∧ ∀ t, Fn t = ∑ i, ∑ j, a i j * ρ t i j := by sorry
