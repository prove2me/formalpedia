-- Prove2me | solution 1 for GlobalTheory.prod_primesBelow_inv_one_sub_one_div_rpow_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T18:40:00.816262+00:00
-- url     : https://prove2.me/submissions/6c746235-efb5-4a06-bd2b-ccab03ab7029

import Mathlib
import Definitions.hex_fc.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProdPrimesBelowInvOneSubOneDivRpowLe
import Theorems.hex_b9.hex_75.Thm_GlobalTheory_tsum_one_div_rpow_one_add_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ (s : ℝ), 0 < s → ∀ N : ℕ, ∏ p ∈ N.primesBelow, (1 - 1 / (p : ℝ) ^ (1 + s))⁻¹ ≤ 1 + 1 / s := by
  intro s hs N
  have hsum : Summable fun n : ℕ => 1 / (n : ℝ) ^ (1 + s) :=
    Real.summable_one_div_nat_rpow.2 (by linarith)
  have hE := EulerProduct.prod_primesBelow_tsum_eq_tsum_smoothNumbers
    (f := fun n : ℕ => 1 / (n : ℝ) ^ (1 + s)) (by simp)
    (fun {m n} _ => by
      simp only [Nat.cast_mul]
      rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), one_div_mul_one_div])
    hsum.norm N
  have hP : ∏ p ∈ N.primesBelow, (1 - 1 / (p : ℝ) ^ (1 + s))⁻¹
      = ∏ p ∈ N.primesBelow, ∑' e : ℕ, 1 / ((p ^ e : ℕ) : ℝ) ^ (1 + s) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).one_lt
    have hp0 : (0 : ℝ) ≤ p := by linarith
    have h1 : (1 : ℝ) < (p : ℝ) ^ (1 + s) := Real.one_lt_rpow hp1 (by linarith)
    rw [← tsum_geometric_of_lt_one (by positivity) ((div_lt_one (by linarith)).2 h1)]
    refine tsum_congr fun e => ?_
    rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) e, ← Real.rpow_mul hp0, mul_comm,
      Real.rpow_mul hp0, Real.rpow_natCast, one_div_pow]
  rw [hP, hE]
  exact (Summable.tsum_subtype_le _ _ (fun n => by positivity) hsum).trans
    (tsum_one_div_rpow_one_add_le hs)
end GlobalTheory
