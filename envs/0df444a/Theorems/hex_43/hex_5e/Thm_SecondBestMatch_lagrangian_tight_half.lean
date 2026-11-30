-- Prove2me | Theorems.hex_43.hex_5e.Thm_SecondBestMatch_lagrangian_tight_half
-- name    : SecondBestMatch.lagrangian_tight_half
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:22:53.916052+00:00
-- url     : https://prove2.me/theorems/435eda33-a54c-5baf-ac8f-61b2a1b4309d
-- title:
--   The half-efficiency Lagrangian bound is approached by bilateral instances
-- statement:
--   For every $\varepsilon>0$ there exist a multiplier $\alpha\ge0$ and a bilateral instance (one buyer, one seller, one edge, $\mathcal F=\{\emptyset,\{(1,1)\}\}$) whose priors are finite-support laws on $[0,1]$, with $\mathrm{FB}>0$, such that every $q\in\mathcal P$ satisfies
--   $$\mathcal G(q)+\alpha\,\mathcal B(q)\le\Bigl(\tfrac12+\varepsilon\Bigr)\mathrm{FB}.$$
--
--   Here $\mathcal G$ and $\mathcal B$ are the ordinary and virtual gains from trade (with the discrete virtual value and virtual cost of Section 3.2). The instances are those of §5.3: with $z=1/(1+\alpha)$, $T_0=1$ and $T_{k+1}=\frac{k+z}{k+1}T_k$, the buyer's value takes values in $\{0,1/N,\dots,1\}$ with $\Pr[V\ge k/N]=T_k$ and the seller's cost is $1-V'$ for an independent copy $V'$ of $V$; then $v+\alpha\phi(v)=-1/N$ below the top value, so the Lagrangian is at most $(1+\alpha)T_N^2$, while $\mathrm{FB}=\frac1N\sum_{k=1}^N T_kT_{N+1-k}$. Letting first $\alpha\to\infty$ and then $N\to\infty$ makes the ratio approach $\tfrac12$.
--
--   Combined with Lemma 3.2 this gives the tightness clause of Theorem 1.1.
-- source:
--   Bei–Li–Wu–Zhou, Second-Best Gains from Trade in Matching Markets, arXiv:2609.18724 (STOC 2027 submission #466, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/466.pdf), Lemma 5.5 and its proof in §5.3, pp.25–26, with the Remark on p.26 ('the half-efficiency bound is approached by first choosing α sufficiently large and then choosing N sufficiently large')

import Mathlib
import Definitions.hex_67.hex_7c.Def_MatchingGFT_TightE_Market
import Definitions.hex_1c.hex_7d.Def_SecondBestMatch_IsUnitMarket
import Definitions.hex_63.hex_48.Def_SecondBestMatch_IsFiniteSupportMarket
import Definitions.hex_1b.hex_b4.Def_SecondBestMatch_InPolytope
import Definitions.hex_f9.hex_d2.Def_SecondBestMatch_ordGFT
import Definitions.hex_7d.hex_97.Def_SecondBestMatch_virtGFT
import Definitions.hex_34.hex_48.Def_SecondBestMatch_firstBestGFT

open MeasureTheory Set MatchingGFT.TightE

namespace SecondBestMatch

/-- The half-efficiency Lagrangian bound is approached (Lemma 5.5 with the Remark on p.26): for
every `ε > 0` there are a multiplier `α ≥ 0` and a bilateral instance with finite-support priors
and `FB > 0` on which every `q ∈ 𝒫` has `𝒢(q) + α ℬ(q) ≤ (1/2 + ε) FB`. -/
theorem lagrangian_tight_half (ε : ℝ) (hε : 0 < ε) :
    ∃ (α : ℝ) (m : Market (Fin 1) (Fin 1)), 0 ≤ α ∧ m.edges = {(0, 0)} ∧
      m.family = {∅, {(0, 0)}} ∧ IsUnitMarket m ∧ IsFiniteSupportMarket m ∧
      0 < firstBestGFT m ∧
      ∀ q, InPolytope m q → ordGFT m q + α * virtGFT m q ≤ (1 / 2 + ε) * firstBestGFT m := by sorry

end SecondBestMatch
