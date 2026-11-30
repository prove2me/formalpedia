-- Prove2me | solution 1 for GlobalTheory.T.summable_twisted_square_coefficients
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:20:38.151029+00:00
-- url     : https://prove2.me/submissions/423aba40-d3d3-4dda-a48a-9117e03561ee

import Mathlib
import Definitions.hex_36.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableTwistedSquareCoefficients
import Mathlib
import Definitions.hex_ee.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableTwistedSquareCoefficientsStatement
import Theorems.hex_dc.hex_c7.Thm_GlobalTheory_CompanionTheory_LSeriesBound_lseriesSummable_twist_squares


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (M N k : ℕ) [NeZero M] (hM : N ∣ M) (χ : DirichletCharacter ℂ N) (a : ℕ → ℂ), 1 ≤ k → (∀ n : ℕ, Nat.Coprime n N → ‖a (n ^ 2)‖ ≤ 2 * (n : ℝ) * (n : ℝ) ^ (k - 1)) → ∀ s : ℂ, 2 < s.re → LSeriesSummable (fun n : ℕ => DirichletCharacter.changeLevel hM χ⁻¹ (n : ZMod M) * a (n ^ 2)) (s + k - 1) := by
  first | exact @GlobalTheory.CompanionTheory.LSeriesBound.lseriesSummable_twist_squares | exact GlobalTheory.CompanionTheory.LSeriesBound.lseriesSummable_twist_squares | (intros; apply GlobalTheory.CompanionTheory.LSeriesBound.lseriesSummable_twist_squares <;> assumption)
end _root_.GlobalTheory.T
