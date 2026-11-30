-- Prove2me | solution 1 for GlobalTheory.ProdNormSum.const_le_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:16:31.974865+00:00
-- url     : https://prove2.me/submissions/d8ee71db-96e6-4c26-b444-1e57deee3b2f

import Mathlib
import Definitions.hex_6d.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeSumProdNormLeOfProdNormLowerBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Set Finset Filter Topology
open GlobalTheory GlobalTheory.ProdNormSum
namespace GlobalTheory.ProdNormSum
theorem _root_.solution (n : ℕ) :
    (3 : ℝ) ^ (2 * n + 5) * ((3 / 2) ^ (2 * n + 4) * ((n : ℝ) / 2 * 4 ^ n)) ≤
      Real.exp (6 * n + 9) := by
  have e : (3 : ℝ) ^ (2 * n + 5) * ((3 / 2) ^ (2 * n + 4) * ((n : ℝ) / 2 * 4 ^ n)) =
      (81 : ℝ) ^ n * n * (19683 / 32) := by
    rw [pow_add, pow_add, pow_mul, pow_mul,
      show ((3 : ℝ) ^ 2) = 9 by norm_num, show ((3 / 2 : ℝ) ^ 2) = 9 / 4 by norm_num,
      show (81 : ℝ) = 9 * (9 / 4) * 4 by norm_num, mul_pow, mul_pow]
    ring
  rw [e]
  have hn : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have h1 : (81 : ℝ) ^ n * n * (19683 / 32) ≤ (162 : ℝ) ^ n * (19683 / 32) := by
    rw [show (162 : ℝ) = 81 * 2 by norm_num, mul_pow]
    gcongr
  have h2 : (162 : ℝ) ^ n * (19683 / 32) ≤ ((2.7 : ℝ) ^ 6) ^ n * (2.7 : ℝ) ^ 9 := by
    gcongr
    · norm_num
    · norm_num
  have h3 : ((2.7 : ℝ) ^ 6) ^ n * (2.7 : ℝ) ^ 9 ≤ Real.exp (6 * n + 9) := by
    rw [← pow_mul, ← pow_add]
    have hx : Real.exp (6 * n + 9) = Real.exp 1 ^ (6 * n + 9) := by
      rw [Real.exp_one_pow]; push_cast; ring_nf
    rw [hx, mul_comm 6 n]
    have := Real.exp_one_gt_d9
    exact pow_le_pow_left₀ (by norm_num) (by linarith) _
  linarith
end GlobalTheory.ProdNormSum
