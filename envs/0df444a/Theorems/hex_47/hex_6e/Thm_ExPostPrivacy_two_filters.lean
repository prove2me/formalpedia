-- Prove2me | Theorems.hex_47.hex_6e.Thm_ExPostPrivacy_two_filters
-- name    : ExPostPrivacy.two_filters
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T04:06:50.129667+00:00
-- url     : https://prove2.me/theorems/476eeb02-7783-516f-8640-cd5d8e390b9d
-- title:
--   Adaptive composition with separate budgets
-- statement:
--   Combining concentrated rounds under $(\varepsilon,\delta)$ and ex-post rounds under $(E,D)$ gives $(\varepsilon+E,\delta+D+\beta)$-DP with conversion slack $\beta$.
-- source:
--   Rogers et al. https://arxiv.org/pdf/2306.13824 Theorem 3

import Definitions.hex_b8.hex_21.Def_ExPostPrivacy_Accounting

open MeasureTheory ProbabilityTheory PrivInfoHier.Main ZCDPtoGDP.Sharp
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem two_filters {X R Y : Type} [MeasurableSpace R] [StandardBorelSpace R]
    [MeasurableSpace Y] [StandardBorelSpace Y] (adj : X → X → Prop)
    (P : Process X R Y) (A : RequestStrategy R Y) (c : Charge R Y)
    (r d b : Rate R Y) (ε δ E D β : ℝ)
    (he : 0 < ε) (hd : 0 ≤ δ) (hE : 0 < E) (hD : 0 ≤ D) (hb : 0 < β) (hb' : β < 1)
    (hs : ∀ x x', adj x x' → EitherKind P x x' c r d b E (separate c r d b ε δ E D β)) :
    ContinualCounting.IsApproxDP adj (output P A (separate c r d b ε δ E D β))
      (ε + E) (δ + D + β) := by sorry

end ExPostPrivacy
