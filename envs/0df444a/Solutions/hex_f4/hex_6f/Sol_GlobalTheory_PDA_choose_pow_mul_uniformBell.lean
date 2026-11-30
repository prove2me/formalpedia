-- Prove2me | solution 1 for GlobalTheory.PDA.choose_pow_mul_uniformBell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:16:18.711935+00:00
-- url     : https://prove2.me/submissions/aad86a0d-0d53-4ebe-a40c-d6dbdea247ca

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_5d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPreDividedPowersAugmentationIdeal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers
open GlobalTheory GlobalTheory.PDA
variable {B : Type} [CommRing B]
open PowerSeries Finset
namespace GlobalTheory.PDA
theorem _root_.solution (m K n : ℕ) (hm : m ≠ 0) (hK : K ≠ 0) :
    (m + K).choose m ^ n * n.uniformBell (m + K) =
      n.factorial * n.uniformBell m * n.uniformBell K * (n * m + n * K).choose (n * m) := by
  have q : ∀ k : ℕ, k ≠ 0 → (n.uniformBell k : ℚ) = (n * k).factorial / ((k.factorial : ℚ) ^ n * n.factorial) := by
    intro k hk
    rw [eq_div_iff (by positivity)]
    exact_mod_cast (by rw [← mul_assoc]; exact Nat.uniformBell_mul_eq n hk)
  have : ((((m + K).choose m ^ n * n.uniformBell (m + K)) : ℕ) : ℚ) =
      ((n.factorial * n.uniformBell m * n.uniformBell K * (n * m + n * K).choose (n * m) : ℕ) : ℚ) := by
    push_cast
    rw [q _ hm, q _ hK, q _ (by omega), Nat.cast_add_choose, Nat.cast_add_choose, mul_add, div_pow]
    field_simp
    ring
  exact_mod_cast this
end GlobalTheory.PDA
