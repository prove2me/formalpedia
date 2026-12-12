-- Prove2me | Theorems.hex_13.hex_b3.Thm_ExPostPrivacy_moment
-- name    : ExPostPrivacy.moment
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T04:07:49.544494+00:00
-- url     : https://prove2.me/theorems/13b3c197-d711-59cd-9b1e-c1dbc8c9dc30
-- title:
--   The stopped Brownian exponential moment
-- statement:
--   For each positive $r$, a Brownian answer with realized cost $c$ satisfies $\mathbb E_P[(dP/dQ)^r\exp(-r(r+1)c)]\le1$. Its two laws are equivalent and the realized charge fits the reservation almost surely.
-- source:
--   Rogers et al. https://arxiv.org/pdf/2306.13824 Lemma 6.1 and §6, stopped report consequence

import Definitions.hex_b8.hex_21.Def_ExPostPrivacy_Accounting

open MeasureTheory ProbabilityTheory PrivInfoHier.Main ZCDPtoGDP.Sharp
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem moment {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y]
    (P Q : Measure Y) (c : Y → ℝ) (hc : Measurable c) (u : ℝ)
    (h : BNR P Q c u) (r : ℝ) (hr : 0 < r) :
    P ≪ Q ∧ Q ≪ P ∧ (∀ᵐ y ∂P, 0 ≤ c y ∧ c y ≤ u) ∧
    (∫⁻ y, (P.rnDeriv Q y)^r * ENNReal.ofReal (Real.exp (-(r*(r+1)*c y))) ∂P) ≤ 1 := by sorry

end ExPostPrivacy
