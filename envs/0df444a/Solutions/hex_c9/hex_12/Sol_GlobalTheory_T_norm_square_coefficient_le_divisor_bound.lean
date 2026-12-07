-- Prove2me | solution 1 for GlobalTheory.T.norm_square_coefficient_le_divisor_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:21:33.535009+00:00
-- url     : https://prove2.me/submissions/2a9f16dc-f259-4981-997d-f02d3bd4dabb

import Mathlib
import Definitions.hex_7d.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormSquareCoefficientLeDivisorBound
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_ce.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormSquareCoefficientLeDivisorBoundStatement
import Theorems.hex_46.hex_18.Thm_GlobalTheory_CompanionTheory_HeckeSq_norm_sq_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k N : ℕ) (χ : DirichletCharacter ℂ N) (a : ℕ → ℂ), IsEig k N χ a → E2a → (∀ p : ℕ, p.Prime → ¬ p ∣ N → ∃ α β : ℂ, α + β = a p ∧ α * β = χ p * (p : ℂ) ^ (k - 1) ∧ ‖α‖ = ‖β‖) → ∀ n : ℕ, Nat.Coprime n N → ‖a (n ^ 2)‖ ≤ (((n ^ 2).divisors.card : ℕ) : ℝ) * (n : ℝ) ^ (k - 1) := by
  first | exact @GlobalTheory.CompanionTheory.HeckeSq.norm_sq_le | exact GlobalTheory.CompanionTheory.HeckeSq.norm_sq_le | (intros; apply GlobalTheory.CompanionTheory.HeckeSq.norm_sq_le <;> assumption)
end _root_.GlobalTheory.T
