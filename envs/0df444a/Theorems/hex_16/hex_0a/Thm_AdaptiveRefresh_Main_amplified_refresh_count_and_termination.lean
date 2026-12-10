-- Prove2me | Theorems.hex_16.hex_0a.Thm_AdaptiveRefresh_Main_amplified_refresh_count_and_termination
-- name    : AdaptiveRefresh.Main.amplified_refresh_count_and_termination
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-10T01:15:13.370009+00:00
-- url     : https://prove2.me/theorems/160ade35-c745-57fa-9ba1-ba12db07adb0
-- title:
--   Amplified prefix refresh count and termination
-- statement:
--   For the confidence-parameterized reference process on a valid unweighted graph, let M=max(2,m) and take the sampling multiplier at least (⌈c⌉+4)². In the sampled branch, except on a set of probability at most M^(−c)/4, every prefix after j deletions has at most 2j+3 refreshes and the run stops by 8(|G|+1)² analytical steps. The reference event covers empty and probability-one inputs through its exact-storage clause.
-- source:
--   Probst Gutenberg, Yeh, and Zöcklein, Adaptive Sparsifier Revisited, Section 4, refresh-count and termination subresult for Theorem 4.1. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/894.pdf

import Mathlib
import Definitions.hex_86.hex_1d.Def_AdaptiveRefresh_Main_BudgetRefresh

open MeasureTheory

namespace AdaptiveRefresh.Main

theorem amplified_refresh_count_and_termination (c : ℝ) (K : ℕ) (hK : (⌈c⌉₊ + 4)^2 ≤ K)
    (n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy)
    (hη : 0 < η) (hu : η < 1/2) (hg : ValidGraph n G) (hm : G.length ≤ m)
    (hw : ∀ e ∈ G, e.weight = 1) :
    continuousTapeLaw (budgetReferenceGood K n m T η G S (fun _ _ => True))ᶜ ≤
      ENNReal.ofReal (budgetFailureHalf m c / 2) := by sorry

end AdaptiveRefresh.Main
