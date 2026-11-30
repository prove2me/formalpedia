-- Prove2me | solution 1 for GlobalTheory.l2_opNorm_gram_exp_sub_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T17:10:51.811422+00:00
-- url     : https://prove2.me/submissions/cba52e73-8965-4f16-84e0-7c4c639bbe3b

import Mathlib
import Definitions.hex_e0.hex_49.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_L2OpNormConjTransposeExpMulSignMulExpSubLe
import Theorems.hex_03.hex_b1.Thm_GlobalTheory_l2_opNorm_diagonal_sign_le
import Theorems.hex_52.hex_07.Thm_GlobalTheory_l2_opNorm_map_star
import Theorems.hex_6b.hex_d5.Thm_GlobalTheory_l2_opNorm_transpose
import Theorems.hex_df.hex_1e.Thm_GlobalTheory_norm_exp_sub_one_sub_le_of_le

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
namespace GlobalTheory
theorem _root_.solution {j : n → ℂ} (hj : ∀ k, j k = 1 ∨ j k = -1)
    {u : Matrix n n ℂ} {ρ : ℝ} (hu : ‖u‖ ≤ ρ) (hρ : ρ ≤ 1 / 10) :
    ‖(exp u)ᵀ * diagonal j * (exp u).map star - diagonal j -
      (uᵀ * diagonal j + diagonal j * u.map star)‖ ≤ 2.2 * ρ ^ 2 := by
  have hv := norm_exp_sub_one_sub_le_of_le hu hρ
  have hρ0 : 0 ≤ ρ := (norm_nonneg u).trans hu
  obtain ⟨v, hvdef⟩ : ∃ v, v = exp u - 1 - u := ⟨_, rfl⟩
  rw [← hvdef] at hv
  have hexp : exp u = 1 + (u + v) := by rw [hvdef]; abel
  have hJ := l2_opNorm_diagonal_sign_le hj
  have hX : ‖u + v‖ ≤ 1.053 * ρ := by
    refine (norm_add_le u v).trans ?_
    nlinarith
  have hstar : (1 + (u + v) : Matrix n n ℂ).map star = 1 + (u.map star + v.map star) := by
    ext a b
    by_cases h : a = b <;> simp [one_apply, h]
  have hstar' : (u + v : Matrix n n ℂ).map star = u.map star + v.map star := by
    ext a b
    simp
  have heq : (exp u)ᵀ * diagonal j * (exp u).map star - diagonal j -
      (uᵀ * diagonal j + diagonal j * u.map star) =
      vᵀ * diagonal j + diagonal j * v.map star + (u + v)ᵀ * diagonal j * (u + v).map star := by
    rw [hexp, hstar, hstar']
    simp only [transpose_add, transpose_one]
    noncomm_ring
  have hl : ∀ A : Matrix n n ℂ, ‖Aᵀ * diagonal j‖ ≤ ‖A‖ := fun A => by
    have := l2_opNorm_mul Aᵀ (diagonal j)
    rw [l2_opNorm_transpose] at this
    nlinarith [norm_nonneg A]
  have hr : ‖diagonal j * v.map star‖ ≤ ‖v‖ := by
    have := l2_opNorm_mul (diagonal j) (v.map star)
    rw [l2_opNorm_map_star] at this
    nlinarith [norm_nonneg v]
  have h3 : ‖(u + v)ᵀ * diagonal j * (u + v).map star‖ ≤ (1.053 * ρ) * (1.053 * ρ) := by
    refine (l2_opNorm_mul _ _).trans ?_
    rw [l2_opNorm_map_star]
    exact mul_le_mul ((hl _).trans hX) hX (norm_nonneg _) (by positivity)
  rw [heq]
  refine norm_add₃_le.trans ?_
  nlinarith [hl v, sq_nonneg ρ]
end GlobalTheory
