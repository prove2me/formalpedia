-- Prove2me | Theorems.hex_28.hex_44.Thm_SecondBestMatch_feasible_virtGFT_nonneg
-- name    : SecondBestMatch.feasible_virtGFT_nonneg
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:21:19.232878+00:00
-- url     : https://prove2.me/theorems/28440618-d9d7-4e75-b259-3e38f9ef3814
-- title:
--   Feasible mechanisms have allocations in $\mathcal P$ with $\mathcal B\ge0$
-- statement:
--   Let $\mathcal I$ be an instance with finite-support priors on $[0,1]$, and let $(q,p,r)$ be a mechanism that is BIC and interim IR on the full report domain and exactly strongly budget balanced at every report profile. Then its allocation rule belongs to the polytope $\mathcal P$ (it is a lottery over $\mathcal F$ at every support profile, buyers' interim service is nondecreasing and sellers' is nonincreasing over the support), and its virtual gains from trade are nonnegative:
--   $$\mathcal B(q)\ge0.$$
--
--   This is the direction 'implementable $\Rightarrow$ $q\in\mathcal P$, $\mathcal B(q)\ge0$' of the primal characterization $\mathrm{SB}=\max_{q\in\mathcal P,\ \mathcal B(q)\ge0}\mathcal G(q)$ of Proposition 3.3: the expected budget surplus, which is $0$ under exact balance, is at most $\mathcal B(q)$ by Lemma 3.2.
-- source:
--   Bei–Li–Wu–Zhou, Second-Best Gains from Trade in Matching Markets, arXiv:2609.18724 (STOC 2027 submission #466, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/466.pdf), Lemma 3.2 and the proof of Proposition 3.3, p.11

import Mathlib
import Definitions.hex_67.hex_7c.Def_MatchingGFT_TightE_Market
import Definitions.hex_1c.hex_7d.Def_SecondBestMatch_IsUnitMarket
import Definitions.hex_63.hex_48.Def_SecondBestMatch_IsFiniteSupportMarket
import Definitions.hex_be.hex_09.Def_SecondBestMatch_IsSBFeasible
import Definitions.hex_1b.hex_b4.Def_SecondBestMatch_InPolytope
import Definitions.hex_7d.hex_97.Def_SecondBestMatch_virtGFT

open MeasureTheory Set MatchingGFT.TightE

namespace SecondBestMatch

/-- For finite-support priors, the allocation rule of every BIC, interim-IR, exactly strongly
budget-balanced mechanism lies in the polytope `𝒫` and has nonnegative virtual gains from trade
(Lemma 3.2 and Proposition 3.3, p.11). -/
theorem feasible_virtGFT_nonneg {B S : Type*} [Fintype B] [Fintype S] [DecidableEq B]
    [DecidableEq S] (m : Market B S) (hm : IsUnitMarket m) (hfs : IsFiniteSupportMarket m)
    (A : Mechanism B S) (hA : IsSBFeasible m A) :
    InPolytope m A.alloc ∧ 0 ≤ virtGFT m A.alloc := by sorry

end SecondBestMatch
