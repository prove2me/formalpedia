-- Prove2me | Theorems.hex_1f.hex_ac.Thm_GlobalTheory_SchrIrred_eq_zero_of_mul_translates
-- name    : GlobalTheory.SchrIrred.eq_zero_of_mul_translates
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:58:09.947071+00:00
-- url     : https://prove2.me/theorems/1fac70bf-45db-5b4e-ac89-57eb7755d4a9
-- title:
--   Schr Irred: eq zero of mul translates
-- statement:
--   The Schr Irred construction uses the eq zero of mul translates property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerInvariantFunctionalZero.lean#L48-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerInvariantFunctionalZero.lean#L48-L101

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

theorem GlobalTheory.SchrIrred.eq_zero_of_mul_translates [FiniteDimensional ℝ V] (T : 𝓢(V, ℂ) →L[ℂ] ℂ) (g : 𝓢(V, ℂ)) (hg : g ≠ 0)
    (hT : ∀ (a : V) (ψ h : 𝓢(V, ℂ)), (∀ x, h x = g (x - a) * ψ x) → T h = 0) : T = 0 := by sorry
