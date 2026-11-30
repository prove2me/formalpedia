-- Prove2me | solution 1 for GlobalTheory.FiniteOrderUnipotent.binom_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:42:19.920563+00:00
-- url     : https://prove2.me/submissions/7bd66508-091d-478f-a452-d2885e214849

import Mathlib
import Definitions.hex_7b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOrderUnipotentAutDivisiblePrimaryEqId

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open GlobalTheory.FiniteOrderUnipotent
open Finset
variable {A : Type} [AddCommGroup A]
namespace GlobalTheory.FiniteOrderUnipotent
theorem _root_.solution (N : AddMonoid.End A) (h : ℕ) (hp : (h + 2).Prime) :
    (N + 1) ^ (h + 2) = 1 + (h + 2) • N
      + (h + 2) • (N ^ 2 * ∑ m ∈ range h, ((h + 2).choose (m + 2) / (h + 2)) • N ^ m)
      + N ^ (h + 2) := by
  rw [(Commute.one_right N).add_pow, sum_range_succ, sum_range_succ', sum_range_succ']
  simp only [one_pow, mul_one]
  have hmid : (∑ m ∈ range h, N ^ (m + 1 + 1) * (((h + 2).choose (m + 1 + 1) : ℕ) : AddMonoid.End A))
      = (h + 2) • (N ^ 2 * ∑ m ∈ range h, ((h + 2).choose (m + 2) / (h + 2)) • N ^ m) := by
    rw [Finset.mul_sum]
    rw [← Finset.sum_nsmul]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hlt : m + 2 < h + 2 := by simp at hm; omega
    have hdvd := hp.dvd_choose_self (k := m + 2) (by omega) hlt
    rw [mul_smul_comm, smul_smul, Nat.mul_div_cancel' hdvd, ← pow_add, ← nsmul_eq_mul']
    congr 2
    omega
  rw [hmid]
  simp only [pow_zero, pow_one, Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self,
    Nat.cast_one, mul_one, zero_add]
  rw [← nsmul_eq_mul']
  abel
end GlobalTheory.FiniteOrderUnipotent
