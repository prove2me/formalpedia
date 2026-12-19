-- Prove2me | Theorems.hex_09.hex_d3.Thm_BoundedRandDistortion_lemma_6_4_pruned_distortion
-- name    : BoundedRandDistortion.lemma_6_4_pruned_distortion
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:23:37.977979+00:00
-- url     : https://prove2.me/theorems/09d35f7a-94e2-521c-b871-43256b6919d9
-- title:
--   Lemma 6.4 — RepApx Pruned Lotteries have distortion at most $(1+2\lambda(\theta,k,\varepsilon))(4/\theta-3)$
-- statement:
--   Let $\theta\in(\frac12,1)$, $\varepsilon\in(0,1)$ and let $k\ge7$ be an integer with $\frac1{k+1}+\varepsilon\le\frac2k$. In every election, every outcome of $(\varepsilon,k,\theta)$-RepApx Pruned Lotteries (for every quasi-kernel and every $\varepsilon$-RepApx Stable $k$-Lottery of the restricted election) has metric distortion at most $(1+2\lambda(\theta,k,\varepsilon))(\frac4\theta-3)$.
--
--   Differences from the source:
--   - encoding: θ ∈ (1/2, 1] → θ ∈ (1/2, 1); reason: at θ = 1 the bound contains θ/(1−θ) = +∞ and is vacuous; only this undefined case is excluded
-- source:
--   arXiv:2602.08871v2, Lemma 6.4, p. 29 (PDF 31)

import Definitions.hex_29.hex_5a.Def_BoundedRandDistortion_IsRepApxPrunedLottery
import Definitions.hex_f1.hex_ad.Def_BoundedRandDistortion_LotteryDistortionAtMost
import Definitions.hex_89.hex_aa.Def_BoundedRandDistortion_lam

set_option autoImplicit false

open scoped Classical BigOperators

namespace BoundedRandDistortion

/-- Lemma 6.4 (PDF p. 31). For `θ ∈ (1/2, 1)`, `ε ∈ (0,1)` and an integer `k ≥ 7` with
`1/(k+1) + ε ≤ 2/k`, every outcome of `(ε, k, θ)`-RepApx Pruned Lotteries (every quasi-kernel,
every RepApx Stable `k`-Lottery of the restricted election) has metric distortion at most
`(1 + 2λ(θ, k, ε)) (4/θ − 3)`. -/
theorem lemma_6_4_pruned_distortion (θ : ℝ) (hθ0 : 1 / 2 < θ) (hθ1 : θ < 1)
    (k : ℕ) (hk : 7 ≤ k) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hc : 1 / ((k : ℝ) + 1) + ε ≤ 2 / (k : ℝ))
    {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] (E : Election V C) (D : C → ℝ)
    (hD : IsRepApxPrunedLottery E ε k θ D) :
    LotteryDistortionAtMost E D ((1 + 2 * lam θ k ε) * (4 / θ - 3)) := by sorry

end BoundedRandDistortion
