-- Prove2me | solution 1 for GlobalTheory.isHermitian_transpose_mul_sign_mul_map_star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:18:42.49101+00:00
-- url     : https://prove2.me/submissions/fea0f282-2771-4222-b273-bb4c341c2747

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
open NormedSpace
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
omit [Fintype m] [DecidableEq m]
namespace GlobalTheory
theorem _root_.solution {j : n → ℂ} (hj : ∀ k, j k = 1 ∨ j k = -1)
    (g : Matrix n m ℂ) : (gᵀ * diagonal j * g.map star).IsHermitian := by
  have hJ : (diagonal j).IsHermitian :=
    isHermitian_diagonal_of_self_adjoint _ (by
      ext k
      rcases hj k with h | h <;> simp [h])
  have : gᵀ = (g.map star)ᴴ := by ext; simp
  rw [this]
  exact isHermitian_conjTranspose_mul_mul _ hJ
end GlobalTheory
