-- Prove2me | solution 1 for CliqueCounting.countingStatement_of_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:18:15.664203+00:00
-- url     : https://prove2.me/submissions/aa45cdd3-5613-4cf5-a8e8-e8a8752eed3b

module
public import Mathlib
public import Definitions.hex_16.hex_50.Def_StabilityLib_CliqueCounting

set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open CliqueCounting
variable {α : Type*} (G : SimpleGraph α) [DecidableRel G.Adj]
namespace CliqueCounting
theorem _root_.solution {r : ℕ} (hr : r ≤ 1) : CountingStatement G r := by
  intro s η d _ _ _ _ _
  have hsub : ∀ i j : Fin r, i = j := fun i j => by ext; omega
  rw [filter_true_of_mem fun x _ i j hij => absurd (hsub i j) hij, card_piFinset,
    Nat.choose_eq_zero_of_lt (by omega)]
  push_cast
  have hP : (0 : ℝ) ≤ ∏ i, (#(s i) : ℝ) := by positivity
  have : (1 : ℝ) / 2 ^ r ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  rw [pow_zero]
  nlinarith
end CliqueCounting
