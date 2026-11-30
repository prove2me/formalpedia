-- Prove2me | solution 1 for GlobalTheory.sum_Icc_one_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:33:27.651548+00:00
-- url     : https://prove2.me/submissions/e072756b-32ce-4e9c-b8ad-f7ef839e9739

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
theorem _root_.solution (f : ℕ → ℝ) (j N : ℕ) (h : j ≤ N) :
    ∑ i ∈ Finset.Icc 1 N, f i =
      ∑ i ∈ Finset.Icc 1 j, f i + ∑ i ∈ Finset.Icc (j + 1) N, f i := by
  induction N, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega : j + 1 ≤ n + 1), ih]
    ring
end GlobalTheory
