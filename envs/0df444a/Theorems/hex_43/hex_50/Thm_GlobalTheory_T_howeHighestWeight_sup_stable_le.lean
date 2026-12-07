-- Prove2me | Theorems.hex_43.hex_50.Thm_GlobalTheory_T_howeHighestWeight_sup_stable_le
-- name    : GlobalTheory.T.howeHighestWeight_sup_stable_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T18:22:40.901024+00:00
-- url     : https://prove2.me/theorems/4350f6b4-fa2b-58d1-894c-f51773ba32b7
-- title:
--   T: howe Highest Weight sup stable le
-- statement:
--   The T construction uses the howe Highest Weight sup stable le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HoweHighestWeightSupStableLeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HoweHighestWeightSupStableLeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_fa.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HoweHighestWeightSupStableLe
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_42.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HoweHighestWeightSupStableLeStatement
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.howeHighestWeight_sup_stable_le : ∀ (p q : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (act : Mat p q →ₗ[ℂ] Module.End ℂ V), Good act → ∀ N N' : Submodule ℂ V, KStable act N → KStable act N' → ∀ μ : Ix p q → ℚ, (N ⊔ N') ⊓ hwSub act μ ≤ (N ⊓ hwSub act μ) ⊔ (N' ⊓ hwSub act μ) := by sorry
