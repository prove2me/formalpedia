-- Prove2me | Theorems.hex_0d.hex_54.Thm_GlobalTheory_T_seminormBallFamily_pow_le_encard_of_linearIndependent
-- name    : GlobalTheory.T.seminormBallFamily_pow_le_encard_of_linearIndependent
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:09:09.679558+00:00
-- url     : https://prove2.me/theorems/0d543931-6813-5323-9e31-89d1ca2e4315
-- title:
--   T: seminorm Ball Family pow le encard of linear Independent
-- statement:
--   The T construction uses the seminorm Ball Family pow le encard of linear Independent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeminormBallFamilyPowLeEncardOfLinearIndependentStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeminormBallFamilyPowLeEncardOfLinearIndependentStatement.lean#L7-L8

import Mathlib
import Definitions.hex_1e.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeminormBallFamilyPowLeEncardOfLinearIndependent
import Definitions.hex_69.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CharZeroFunctionField
import Definitions.hex_72.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeminormBallFamilyPowLeEncardOfLinearIndependentStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory GlobalTheory.VolBr
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.seminormBallFamily_pow_le_encard_of_linearIndependent : ∀ (G : Type) [AddCommGroup G] (Λ : AddSubgroup G) (B : ℝ → Set G), IsBallFam Λ B → ∀ (r Q : ℕ) (R : ℝ) (v : Fin r → G), 0 ≤ R → LinearIndependent ℤ v → (∀ j, v j ∈ B R) → ((Q ^ r : ℕ) : ℕ∞) ≤ (B (r * Q * R)).encard := by sorry
