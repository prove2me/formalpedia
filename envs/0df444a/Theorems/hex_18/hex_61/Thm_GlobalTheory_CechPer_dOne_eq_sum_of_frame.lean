-- Prove2me | Theorems.hex_18.hex_61.Thm_GlobalTheory_CechPer_dOne_eq_sum_of_frame
-- name    : GlobalTheory.CechPer.dOne_eq_sum_of_frame
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:11:03.472742+00:00
-- url     : https://prove2.me/theorems/18613bd5-4764-4b0e-88b1-365a7c04949e
-- title:
--   Cech Per: d One eq sum of frame
-- statement:
--   The Cech Per construction uses the d One eq sum of frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeRhamDerivativeEqZeroOfSymmetricFrame.lean#L28-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeRhamDerivativeEqZeroOfSymmetricFrame.lean#L28-L59

import Mathlib
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
import Definitions.hex_d6.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamDerivativeEqZeroOfSymmetricFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open KaehlerDifferential GlobalTheory.CechDR
open GlobalTheory GlobalTheory.CechPer

theorem GlobalTheory.CechPer.dOne_eq_sum_of_frame {B : Type} [CommRing B] [Algebra ℂ B] {g : ℕ}
    (d : Fin g → Derivation ℂ B B) (ω : Fin g → Ω[B⁄ℂ])
    (hc : ∀ a b x, d a (d b x) = d b (d a x))
    (hf : ∀ ξ, ξ = ∑ a, (d a).liftKaehlerDifferential ξ • ω a) (ξ : Ω[B⁄ℂ]) :
    dOne ℂ B ξ = ∑ b, ∑ c, d b ((d c).liftKaehlerDifferential ξ) • wedge ℂ B (ω b) (ω c) := by sorry
