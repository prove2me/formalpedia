-- Prove2me | solution 1 for GlobalTheory.T.iterated_derivative_gaussian_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:36:11.069404+00:00
-- url     : https://prove2.me/submissions/54490a0f-d983-48ef-bcb2-d3f49645417d

import Mathlib
import Definitions.hex_7d.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedDerivativeGaussianBound
import Mathlib
import Definitions.hex_31.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedDerivativeGaussianBoundStatement
import Theorems.hex_ba.hex_29.Thm_GlobalTheory_norm_iteratedDeriv_sq_le_of_gaussian_growth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (f : ℂ → ℂ) (a S : ℝ) (n i : ℕ), Differentiable ℂ f → 0 ≤ a → 1 ≤ n → (∀ t : ℂ, ‖f t‖ ^ 2 ≤ S ^ 2 * Real.exp (n * a * ‖t‖ ^ 2)) → ‖iteratedDeriv i f 0‖ ^ 2 ≤ (√(Real.exp 1 * n * i) ^ i * √a ^ i) ^ 2 * S ^ 2 := by
  first | exact @GlobalTheory.norm_iteratedDeriv_sq_le_of_gaussian_growth | exact GlobalTheory.norm_iteratedDeriv_sq_le_of_gaussian_growth | (intros; apply GlobalTheory.norm_iteratedDeriv_sq_le_of_gaussian_growth <;> assumption)
end _root_.GlobalTheory.T
