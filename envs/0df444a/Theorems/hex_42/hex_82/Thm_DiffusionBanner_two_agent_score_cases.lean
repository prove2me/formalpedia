-- Prove2me | Theorems.hex_42.hex_82.Thm_DiffusionBanner_two_agent_score_cases
-- name    : DiffusionBanner.two_agent_score_cases
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:30:25.950585+00:00
-- url     : https://prove2.me/theorems/4282bf2a-99a3-5de5-a5d9-b680b0fb812d
-- title:
--   Equal bids give the joint-prompt score; a fully dominant bidder gets its own score (Eq. (5))
-- statement:
--   Let $b_1\ge b_2\ge0$ with $b_1+b_2>0$, and let $s_{12}=s_t(x\mid c,c_{1,2})$, $s_1=s_t(x\mid c,c_1)$ be vectors of a real vector space. For the two-agent composite score (5):
--
--   1. **(equal bids)** if $b_1=b_2$, then $b_1^{(1)}=1/2$, $w^{(1)}=0$ and $s_t^{(1,2)}(x)=s_{12}$;
--   2. **(dominant bidder)** if $b_1^{(1)}=1$, then $w^{(1)}=1$ and $s_t^{(1,2)}(x)=s_1$.
--
--   Differences from the source:
--   - encoding: bids b_1 ≥ b_2 ≥ 0 → b_1 ≥ b_2 ≥ 0 and b_1 + b_2 > 0; reason: excludes only b_1 = b_2 = 0, where b_1^(1) = 0/0 is undefined in the paper
--   - generalization: conditional scores s_t(x | ·) → arbitrary vectors of a real module E; reason: (5) is a linear combination; the score vectors (or score fields) of the paper are elements of such a module
-- source:
--   Sun, Huang, Zhu, Daras and Daskalakis, Diffusion Based Auctions for Multi-Winner Banner Ads, arXiv:2610.14473v1, Section 3.4, p. 10

import Mathlib
import Definitions.hex_e9.hex_4a.Def_DiffusionBanner_TwoAgentScore

namespace DiffusionBanner

/-- **Equal-bid and dominant-bidder cases of Eq. (5)** (Sun, Huang, Zhu, Daras and Daskalakis,
*Diffusion Based Auctions for Multi-Winner Banner Ads*, arXiv:2610.14473v1, Section 3.4,
equal-bid and dominant-bidder cases of Eq. (5), p. 10).

Let `b₁ ≥ b₂ ≥ 0` with `b₁ + b₂ > 0`, and let `s12 = s_t(x | c, c_{1,2})`, `s1 = s_t(x | c, c_1)`
be vectors of a real module. Then
(equal bids) if `b₁ = b₂`, then `b₁⁽¹⁾ = 1/2`, `w⁽¹⁾ = 0` and `s_t^{(1,2)}(x) = s12`; and
(dominant bidder) if `b₁⁽¹⁾ = 1`, then `w⁽¹⁾ = 1` and `s_t^{(1,2)}(x) = s1`.

**Formalization Note.** `0 < b₁ + b₂` excludes `b₁ = b₂ = 0`, where `b₁⁽¹⁾ = 0/0` is undefined in
the paper (Lean's junk value `0/0 = 0` would give `w⁽¹⁾ = −1`). Scores are elements of a real
module `E`. -/
theorem two_agent_score_cases {E : Type*} [AddCommGroup E] [Module ℝ E]
    (b₁ b₂ : ℝ) (s12 s1 : E) (hb₂ : 0 ≤ b₂) (hle : b₂ ≤ b₁) (hpos : 0 < b₁ + b₂) :
    (b₁ = b₂ →
        twoAgentNormalizedBid b₁ b₂ = 1 / 2 ∧ twoAgentWeight b₁ b₂ = 0 ∧
          twoAgentCompositeScore b₁ b₂ s12 s1 = s12) ∧
      (twoAgentNormalizedBid b₁ b₂ = 1 →
        twoAgentWeight b₁ b₂ = 1 ∧ twoAgentCompositeScore b₁ b₂ s12 s1 = s1) := by sorry

end DiffusionBanner
