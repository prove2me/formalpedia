-- Prove2me | Theorems.hex_46.hex_71.Thm_GlobalTheory_T_finite_dimensional_translates_decomposition
-- name    : GlobalTheory.T.finite_dimensional_translates_decomposition
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:22:59.466956+00:00
-- url     : https://prove2.me/theorems/4671f57f-81a5-5afc-8c5a-15d6c968fff5
-- title:
--   T: finite dimensional translates decomposition
-- statement:
--   The T construction uses the finite dimensional translates decomposition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalTranslatesDecompositionStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalTranslatesDecompositionStatement.lean#L5-L6

import Mathlib
import Definitions.hex_0e.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalTranslatesDecomposition
import Mathlib
import Definitions.hex_df.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalTranslatesDecompositionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finite_dimensional_translates_decomposition : ∀ (A : Type) [CommGroup A] (Fn : A → ℂ) (Γ U S : Set A) (C : Finset A), (∀ γ ∈ Γ, ∀ t, Fn (γ * t) = Fn t) → (∀ u ∈ U, ∀ t, Fn (t * u) = Fn t) → (∀ t, ∃ γ ∈ Γ, ∃ c ∈ C, ∃ a ∈ S, ∃ u ∈ U, t = γ * c * a * u) → (∀ b : A, FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun a : S => fun a' : S => Fn (b * a' * a)))) → FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun s : A => fun t => Fn (t * s))) := by sorry
