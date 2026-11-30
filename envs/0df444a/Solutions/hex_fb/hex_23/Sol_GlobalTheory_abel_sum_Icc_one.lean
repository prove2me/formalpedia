-- Prove2me | solution 1 for GlobalTheory.abel_sum_Icc_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:48:53.27793+00:00
-- url     : https://prove2.me/submissions/00b0243a-570e-40f8-8724-08b5bd3e29c8

import Mathlib
import Definitions.hex_0b.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightAbelDecomposition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexOrder Matrix
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (lam x : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) :
    ∑ i ∈ Finset.Icc 1 n, lam i * x i =
      (∑ i ∈ Finset.Ico 1 n, (lam i - lam (i + 1)) * ∑ l ∈ Finset.Icc 1 i, x l) +
        lam n * ∑ l ∈ Finset.Icc 1 n, x l := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Ico_succ_top hn,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1) x, ih]
    ring
end GlobalTheory
