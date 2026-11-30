-- Prove2me | solution 1 for GlobalTheory.eq_zero_of_scaled_along_perm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:21:31.413586+00:00
-- url     : https://prove2.me/submissions/784f2719-e6b9-4a03-82f3-49e25954f42b

import Mathlib
import Definitions.hex_71.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfScaledAlongPerm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] (φ : Equiv.Perm ι) (p : ℕ) (h : ι → ℤ), 2 ≤ p → (∀ σ, h (φ σ) = p * h σ) → ∀ σ, h σ = 0 := by
  intro ι _ φ p h hp hφ σ
  have key : ∀ k : ℕ, h ((φ ^ k) σ) = (p : ℤ) ^ k * h σ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, hφ, ih]; ring
  have hpos : 0 < orderOf φ := orderOf_pos φ
  have hk := key (orderOf φ)
  rw [pow_orderOf_eq_one, Equiv.Perm.one_apply] at hk
  have hp1 : (1 : ℤ) < p := by exact_mod_cast (show 1 < p by omega)
  have hp' : (1 : ℤ) < (p : ℤ) ^ (orderOf φ) := one_lt_pow₀ hp1 hpos.ne'
  have hz : ((p : ℤ) ^ (orderOf φ) - 1) * h σ = 0 := by linear_combination -hk
  rcases mul_eq_zero.mp hz with h1 | h1
  · linarith
  · exact h1
end GlobalTheory
