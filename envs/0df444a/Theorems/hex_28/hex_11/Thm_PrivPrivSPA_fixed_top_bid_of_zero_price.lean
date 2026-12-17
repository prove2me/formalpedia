-- Prove2me | Theorems.hex_28.hex_11.Thm_PrivPrivSPA_fixed_top_bid_of_zero_price
-- name    : PrivPrivSPA.fixed_top_bid_of_zero_price
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T17:14:21.324025+00:00
-- url     : https://prove2.me/theorems/2811f841-f7a8-51e8-9726-f0e03fca4003
-- title:
--   Independent nonnegative bids at zero price have a fixed top bidder
-- statement:
--   For finitely many mutually independent, almost surely nonnegative bids $b_i$, with at least two bidders, suppose the second-highest bid vanishes almost surely. Then $$\exists i,\quad b_i=\max_j b_j\quad\text{almost surely}.$$ The index is fixed before the bids are realized, even when several bids tie.
-- source:
--   Liu, Tang, Wang and Zhang, https://arxiv.org/pdf/2604.24530v2, Appendix B, proof of Theorem 4.1, Cases 1–3, pp. 30–31.

import Definitions.hex_31.hex_c2.Def_PrivPrivSPA_Auction
import Mathlib
open PrivPrivSPA MeasureTheory ProbabilityTheory

theorem PrivPrivSPA.fixed_top_bid_of_zero_price {N : ℕ} (hN : 2 ≤ N) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (b : Fin N → Ω → ℝ) (hind : iIndepFun b μ)
    (hpos : ∀ᵐ x ∂μ, ∀ i, 0 ≤ b i x)
    (hzero : ∀ᵐ x ∂μ, secmax (fun i => b i x) = 0) :
    ∃ i, ∀ᵐ x ∂μ, b i x = maxv (fun j => b j x) := by sorry
