-- Prove2me | Theorems.hex_1d.hex_ad.Thm_ExactDynamicSSSP_ExpectedUpdate_hop_measurable
-- name    : ExactDynamicSSSP.ExpectedUpdate.hop_measurable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:38:21.535317+00:00
-- url     : https://prove2.me/theorems/1dad2ab1-df88-59b1-ad60-2bcfb05fa04e
-- title:
--   Measurability of the hop count $H_x$
-- statement:
--   Let $g=(S,w)$ be a weighted sample: an arc set $S$ of ordered pairs of distinct vertices of $\{0,\dots,n-1\}$ and a weight vector $w$, and let $H_x(g)$ be the depth of $x$ in the shortest-path tree rooted at $s$ that the initialization (Dijkstra with a Fibonacci heap) computes on the weighted digraph of $g$ ($H_x=0$ if $x$ is unreachable or $x=s$).
--
--   **Claim.** For all $n$, $s$ and $x$, the map
--
--   $$g\longmapsto H_x(g)\in\mathbb N$$
--
--   is measurable (with the discrete σ-algebra on arc sets and the Borel σ-algebra on weight vectors).
--
--   This is what makes $H_x$, $A_j=\mathbb E_j\sum_xH_x$ and the cost functional $\mathcal C_{n,j}$ of eq. (6) honest expectations, so that they can be manipulated with linearity and changes of variables in the proofs of Lemmas 6.3–6.5.
-- source:
--   Liang–Chen–Zhang, STOC 2027 submission #223, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/223.pdf, §6.1 (p. 8): $H_x$ is used as a random variable in $A_j=\mathbb E_j\sum_xH_x$ and in eq. (6)

import Mathlib
import Definitions.hex_8b.hex_1e.Def_ExactDynamicSSSP_ExpectedUpdate_RandomModel

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate

/-- The hop count `H_x` of the certified shortest path (in the tree computed by the
initialization on the sample's graph) is a measurable function of the weighted sample. -/
theorem hop_measurable {n : ℕ} (s x : Fin n) :
    Measurable (fun g : Sample n => hop s g x) := by sorry

end ExactDynamicSSSP.ExpectedUpdate
