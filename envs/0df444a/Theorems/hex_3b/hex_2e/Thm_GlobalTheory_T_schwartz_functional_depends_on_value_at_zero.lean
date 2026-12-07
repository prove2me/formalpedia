-- Prove2me | Theorems.hex_3b.hex_2e.Thm_GlobalTheory_T_schwartz_functional_depends_on_value_at_zero
-- name    : GlobalTheory.T.schwartz_functional_depends_on_value_at_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:55:06.177424+00:00
-- url     : https://prove2.me/theorems/3b2e9d58-6535-533d-b783-d99a725c875f
-- title:
--   T: schwartz functional depends on value at zero
-- statement:
--   The T construction uses the schwartz functional depends on value at zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzFunctionalDependsOnValueAtZeroStatement.lean#L6-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzFunctionalDependsOnValueAtZeroStatement.lean#L6-L10

import Mathlib
import Definitions.hex_b0.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFunctionalDependsOnValueAtZero
import Mathlib
import Definitions.hex_45.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPApply
import Definitions.hex_76.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFunctionalDependsOnValueAtZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.schwartz_functional_depends_on_value_at_zero : ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (ℓ : SchwartzMap Y ℂ →L[ℂ] ℂ),
    (∀ L : Y →ₗ[ℝ] ℝ, ∀ f g : SchwartzMap Y ℂ, ⇑g = (fun x => GlobalTheory.ArchSch.ech (L x) * f x) → ℓ g = ℓ f) →
    ∀ f g : SchwartzMap Y ℂ, f 0 = g 0 → ℓ f = ℓ g := by sorry
