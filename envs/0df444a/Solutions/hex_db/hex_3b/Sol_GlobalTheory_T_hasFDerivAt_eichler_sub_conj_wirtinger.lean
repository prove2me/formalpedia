-- Prove2me | solution 1 for GlobalTheory.T.hasFDerivAt_eichler_sub_conj_wirtinger
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:54:07.209031+00:00
-- url     : https://prove2.me/submissions/670b48b9-d123-493c-81d2-75d23ace903c

import Mathlib
import Definitions.hex_a3.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WirtingerEichler
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_a7.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WirtingerEichlerStatement
import Theorems.hex_d0.hex_a0.Thm_GlobalTheory_EichlerDbar_wirtinger_eichler


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (w : ℕ) (f h : ℍ → ℂ) (p : ℂ[X]), MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f → MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h → ∀ s : ℂ, 0 < s.im → ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt (fun z : ℂ => (eichler w f (ofComplex z) - (eichler w h (ofComplex z)).map (starRingEnd ℂ) - p).eval z) L s ∧ L Complex.I - Complex.I * L 1 = 2 * Complex.I * (s - (starRingEnd ℂ) s) ^ w * (starRingEnd ℂ) (h (ofComplex s)) := by
  first | exact @GlobalTheory.EichlerDbar.wirtinger_eichler | exact GlobalTheory.EichlerDbar.wirtinger_eichler | (intros; apply GlobalTheory.EichlerDbar.wirtinger_eichler <;> assumption)
end _root_.GlobalTheory.T
