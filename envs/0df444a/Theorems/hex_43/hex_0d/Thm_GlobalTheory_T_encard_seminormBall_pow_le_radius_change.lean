-- Prove2me | Theorems.hex_43.hex_0d.Thm_GlobalTheory_T_encard_seminormBall_pow_le_radius_change
-- name    : GlobalTheory.T.encard_seminormBall_pow_le_radius_change
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:45:48.864043+00:00
-- url     : https://prove2.me/theorems/430d8308-3cd4-5aa2-9c7a-3174e6ab7fa6
-- title:
--   T: encard seminorm Ball pow le radius change
-- statement:
--   The T construction uses the encard seminorm Ball pow le radius change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EncardSeminormBallPowLeRadiusChangeStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EncardSeminormBallPowLeRadiusChangeStatement.lean#L6-L7

import Mathlib
import Definitions.hex_20.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EncardSeminormBallPowLeRadiusChange
import Definitions.hex_69.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CharZeroFunctionField
import Definitions.hex_9d.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EncardSeminormBallPowLeRadiusChangeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology GlobalTheory.VolBr
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.encard_seminormBall_pow_le_radius_change : ∀ (G : Type) [AddCommGroup G] (Λ : AddSubgroup G) (B : ℝ → Set G), IsBallFam Λ B → ∀ (R : ℝ) (Q e : ℕ), 1 ≤ R → 2 * R + 1 ≤ Q → (B R).Finite → (B R).encard ^ e ≤ (B 1).encard ^ e * (B (R * Q ^ e)).encard := by sorry
