-- Prove2me | Theorems.hex_09.hex_bc.Thm_SimpleDynMech_remove_isolated_lottery
-- name    : SimpleDynMech.remove_isolated_lottery
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T22:53:04.299267+00:00
-- url     : https://prove2.me/theorems/09bc4ad8-1132-52d7-96d5-8a8493c853bf
-- title:
--   Removing an isolated lottery type while preserving capacity
-- statement:
--   In a market whose allocations mix two cutoffs in each period, fix one period. The allocations can be revised from that period onward so that, if both partial and certain service occur there, two distinct types receive partial service. The new allocations are still two-cut mixtures, sell weakly fewer units and earn weakly more revenue. This handles coincident open and closed cutoffs for distributions with atoms.
-- source:
--   Correa, Cristi and Vargas Koch, https://arxiv.org/pdf/2410.11738v1, proof of Theorem 1, pp. 16–18. Auxiliary refinement for coincident open and closed cutoffs in the strict-price conclusion on p. 18.

import Definitions.hex_f3.hex_e1.Def_SimpleDynMech_LotteryTies
open SimpleDynMech Set

theorem SimpleDynMech.remove_isolated_lottery (m : Market) (r : ℕ → ℝ → ℝ) (hr : ∀ t < m.T, CutMixture 2 (r t))
    (s : ℕ) (hs : s < m.T) :
    ∃ R : ℕ → ℝ → ℝ, (∀ t < s, R t = r t) ∧ (∀ t < m.T, CutMixture 2 (R t)) ∧
      HasLotteryInterval (R s) ∧ allocationSold m R ≤ allocationSold m r ∧
      allocationRevenue m r ≤ allocationRevenue m R := by sorry
