-- Prove2me | Theorems.hex_35.hex_c4.Thm_SecondBestMatch_roundedMarket_finiteSupport
-- name    : SecondBestMatch.roundedMarket_finiteSupport
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:21:22.155145+00:00
-- url     : https://prove2.me/theorems/35c49221-4375-56c0-9065-f46b015ffa81
-- title:
--   The rounded instance $\mathcal I_n$ has finite-support priors on $[0,1]$
-- statement:
--   Let $\mathcal I$ be an instance whose priors are Borel probability measures on $[0,1]$, and for $n\ge0$ let $\delta_n=2^{-n}$. The rounded instance $\mathcal I_n$ has the same agents, edges and feasible family, buyer values rounded down, $v\mapsto \delta_n\lfloor v/\delta_n\rfloor$, and seller costs rounded up and capped, $c\mapsto\min\{1,\delta_n\lceil c/\delta_n\rceil\}$; its priors are the push-forwards of the original priors.
--
--   Then $\mathcal I_n$ is again an instance with priors on $[0,1]$ (a nonempty downward-closed family of matchings and laws of nonnegative types), and every prior of $\mathcal I_n$ has finite support, contained in the grid $\{0,\delta_n,2\delta_n,\dots,1\}$.
--
--   This is the bookkeeping fact that lets the finite-support half-efficiency theorem be applied to $\mathcal I_n$ in the proof of Proposition 3.1.
-- source:
--   Bei–Li–Wu–Zhou, Second-Best Gains from Trade in Matching Markets, arXiv:2609.18724 (STOC 2027 submission #466, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/466.pdf), Appendix C p.33 (definition of the rounded instance I_n: 'the rounded priors remain mutually independent and have finite support')

import Mathlib
import Definitions.hex_67.hex_7c.Def_MatchingGFT_TightE_Market
import Definitions.hex_1c.hex_7d.Def_SecondBestMatch_IsUnitMarket
import Definitions.hex_63.hex_48.Def_SecondBestMatch_IsFiniteSupportMarket
import Definitions.hex_9a.hex_84.Def_SecondBestMatch_roundedMarket

open MeasureTheory Set MatchingGFT.TightE

namespace SecondBestMatch

/-- The rounded instance `ℐ_n` of an instance with priors on `[0, 1]` is again an instance with
priors on `[0, 1]`, and all its priors have finite support. -/
theorem roundedMarket_finiteSupport {B S : Type*} (m : Market B S) (hm : IsUnitMarket m) (n : ℕ) :
    IsUnitMarket (roundedMarket m n) ∧ IsFiniteSupportMarket (roundedMarket m n) := by sorry

end SecondBestMatch
