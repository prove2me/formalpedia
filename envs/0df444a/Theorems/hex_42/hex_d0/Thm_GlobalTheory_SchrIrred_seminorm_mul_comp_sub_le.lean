-- Prove2me | Theorems.hex_42.hex_d0.Thm_GlobalTheory_SchrIrred_seminorm_mul_comp_sub_le
-- name    : GlobalTheory.SchrIrred.seminorm_mul_comp_sub_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:57:39.784485+00:00
-- url     : https://prove2.me/theorems/42d0f918-fb40-5148-9272-74728ad053fc
-- title:
--   Schr Irred: seminorm mul comp sub le
-- statement:
--   The Schr Irred construction uses the seminorm mul comp sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerInvariantFunctionalZero.lean#L15-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerInvariantFunctionalZero.lean#L15-L46

import Mathlib
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_50.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegral
import Definitions.hex_f7.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeShiftedCutoffSummable
import Definitions.hex_d9.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModulatedSchwartzSeminormPolynomial
import Definitions.hex_41.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerInvariantFunctionalZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped SchwartzMap
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.SchrIrred
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem GlobalTheory.SchrIrred.seminorm_mul_comp_sub_le (h f : 𝓢(V, ℂ)) (k n N : ℕ) : ∃ C : ℝ, ∀ (l : V) (u : 𝓢(V, ℂ)),
    (∀ x, u x = h x * f (x - l)) → SchwartzMap.seminorm ℂ k n u ≤ C * ((1 + ‖l‖)⁻¹) ^ N := by sorry
