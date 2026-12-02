-- Prove2me | Theorems.hex_31.hex_5e.Thm_Prove2MePinnedDistance_mean_gap
-- name    : Prove2MePinnedDistance.mean_gap
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-02T05:04:47.648431+00:00
-- url     : https://prove2.me/theorems/315e1a3c-ad9a-597f-a1cc-9d1b98dd2427
-- title:
--   The mean pinned-distance gap under either general-position hypothesis
-- statement:
--   There are absolute constants η > 0 and n₀ such that for every planar n-point set with n ≥ n₀ and either no three collinear or no four cocircular, the sum over pins of the number of distinct positive distances exceeds (1/3 + η)n². [Original source](https://users.renyi.hu/~p_erdos/1987-27.pdf#page=2) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/erdos-general-position-pinned-distances/ARBITRARY-COLLINEARITIES.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/erdos-general-position-pinned-distances/UNRESTRICTED-REVIEW.md)
-- source:
--   Erdős, Some combinatorial and metric problems in geometry (1987), §1, equations (3)–(5); Erdős Problems #654, https://users.renyi.hu/~p_erdos/1987-27.pdf#page=2

import Definitions.hex_c5.hex_a1.Def_Prove2MePinnedDistance

open Prove2MePinnedDistance

open scoped BigOperators

theorem Prove2MePinnedDistance.mean_gap :
    ∃ (η : ℝ) (N : ℕ), 0 < η ∧ ∀ P : Finset Plane, N ≤ P.card →
      (noThreeCollinear P ∨ noFourCocircular P) →
      (1 / 3 + η) * (P.card : ℝ)^2 < ∑ p ∈ P, (pinnedCount P p : ℝ) := by sorry
