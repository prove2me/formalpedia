-- Prove2me | Theorems.hex_2a.hex_b7.Thm_BoundedRandDistortion_lemma_4_8_cost_ratio
-- name    : BoundedRandDistortion.lemma_4_8_cost_ratio
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:12:05.944009+00:00
-- url     : https://prove2.me/theorems/2ab76e31-c7cc-5244-90fb-569dc962b37c
-- title:
--   Lemma 4.8 — social-cost ratio from a weighted two-step path
-- statement:
--   Let $d$ be a pseudometric consistent with the profile and $i^*$ a candidate of minimum social cost. If $s_{j\succ k}\ge\theta$ and $s_{k\succ i^*}\ge\frac12-\theta$ for some $\theta\in(0,\frac12)$, then $\mathrm{SC}(j)\le\big(1+2\max\{\frac1{1/2-\theta},\frac{1-\theta}\theta\}\big)\mathrm{SC}(i^*)$.
--
--   Differences from the source: none.
-- source:
--   arXiv:2602.08871v2, Lemma 4.8, p. 22 (PDF 24)

import Definitions.hex_f1.hex_ad.Def_BoundedRandDistortion_LotteryDistortionAtMost

set_option autoImplicit false

open scoped Classical BigOperators

namespace BoundedRandDistortion

/-- Lemma 4.8 (PDF p. 24). Let `d` be a pseudometric consistent with the profile and `i*` a
candidate of minimum social cost. If `s_{j≻k} ≥ θ` and `s_{k≻i*} ≥ 1/2 − θ` for some
`θ ∈ (0, 1/2)`, then `SC(j) ≤ (1 + 2 max{1/(1/2 − θ), (1−θ)/θ}) SC(i*)`. -/
theorem lemma_4_8_cost_ratio {V C : Type*} [Fintype V] [Fintype C] [Nonempty V]
    (E : Election V C) (d : V ⊕ C → V ⊕ C → ℝ) (hd : IsPseudometric d)
    (hcons : IsConsistent E d) (istar : C) (hopt : ∀ i, socialCost d istar ≤ socialCost d i)
    (j k : C) (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2)
    (hjk : θ ≤ sPair E j k) (hki : 1 / 2 - θ ≤ sPair E k istar) :
    socialCost d j ≤ (1 + 2 * max (1 / (1 / 2 - θ)) ((1 - θ) / θ)) * socialCost d istar := by sorry

end BoundedRandDistortion
