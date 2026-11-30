-- Prove2me | Theorems.hex_27.hex_03.Thm_GlobalTheory_T_primaryTorsion_divisible_and_torsion_eq_ideal_torsion
-- name    : GlobalTheory.T.primaryTorsion_divisible_and_torsion_eq_ideal_torsion
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:32:50.722534+00:00
-- url     : https://prove2.me/theorems/27030bdf-80fd-5007-927e-a9589abe15fa
-- title:
--   T: primary Torsion divisible and torsion eq ideal torsion
-- statement:
--   The T construction uses the primary Torsion divisible and torsion eq ideal torsion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimaryTorsionDivisibleAndTorsionEqIdealTorsionStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimaryTorsionDivisibleAndTorsionEqIdealTorsionStatement.lean#L6-L7

import Mathlib
import Definitions.hex_93.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimaryTorsionDivisibleAndTorsionEqIdealTorsion
import Mathlib
import Definitions.hex_34.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimaryTorsionDivisibleAndTorsionEqIdealTorsionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.primaryTorsion_divisible_and_torsion_eq_ideal_torsion : ∀ (E : Type) [Field E] [NumberField E] (M : Type) [AddCommGroup M] [Module (𝓞 E) M] (g : ℕ) (I : Ideal (𝓞 E)), g.Prime → Ideal.absNorm I = g → (g : 𝓞 E) ∉ I ^ 2 → (∀ x : M, ∃ y : M, g • y = x) → (∀ (j : ℕ) (x : M), (∀ a ∈ I ^ j, a • x = 0) → ∃ y : M, g • y = x ∧ ∀ a ∈ I ^ (j + 1), a • y = 0) ∧ (∀ (j : ℕ) (x : M), (∀ a ∈ I ^ j, a • x = 0) → g • x = 0 → ∀ a ∈ I, a • x = 0) := by sorry
