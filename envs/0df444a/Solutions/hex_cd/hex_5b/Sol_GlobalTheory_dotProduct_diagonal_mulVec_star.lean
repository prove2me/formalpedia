-- Prove2me | solution 1 for GlobalTheory.dotProduct_diagonal_mulVec_star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:20:26.750446+00:00
-- url     : https://prove2.me/submissions/13fc5589-eb4f-4403-a265-667fc4e2ec12

import Mathlib
import Definitions.hex_e0.hex_49.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_L2OpNormConjTransposeExpMulSignMulExpSubLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
open GlobalTheory
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
omit [DecidableEq m]
namespace GlobalTheory
theorem _root_.solution (d x : n → ℂ) :
    x ⬝ᵥ diagonal d *ᵥ star x = ∑ k, d k * ((‖x k‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  simp only [Complex.star_def]
  ring
end GlobalTheory
