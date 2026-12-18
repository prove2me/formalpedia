-- Prove2me | Theorems.hex_15.hex_f0.Thm_NatInvMeasMWU_proposition_4_4
-- name    : NatInvMeasMWU.proposition_4_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:09:52.159952+00:00
-- url     : https://prove2.me/theorems/15f0d747-cb5e-558a-b3e5-f8e3c6fa6380
-- title:
--   Proposition 4.4 — the support of an ergodic acim of a smooth multimodal map with negative Schwarzian derivative is a cycle of intervals
-- statement:
--   Let $f:[0,1]\to[0,1]$ be $C^\infty$ on $[0,1]$ with finitely many critical points, all non-degenerate ($f''\ne0$), and negative Schwarzian derivative off the critical points. Let $\mu$ be an ergodic $f$-invariant Borel probability measure on $[0,1]$, absolutely continuous with respect to Lebesgue measure. Then the support of $\mu$ is a cycle of intervals: $\operatorname{supp}\mu=J_0\cup\dots\cup J_{k-1}$ with $k\ge1$ non-degenerate closed intervals with pairwise disjoint interiors and $f(J_i)\subseteq J_{i+1\bmod k}$.
--
--   Differences from the source:
--   - generalization: f multimodal (piecewise monotone with turning points) → f smooth with finitely many critical points, possibly none; reason: smoothness and finitely many critical points make f piecewise strictly monotone; with no critical point f is monotone and has no ergodic acim, so the extra case is vacuous and every multimodal map is an instance
--   - reading: "smooth", derivatives at the endpoints of [0,1] → C^∞ on [0,1] with derivatives taken within [0,1] (one-sided at 0 and 1); reason: f is only given on [0,1]
--   - reading: "absolutely continuous (ergodic) measure" → ergodic (hence invariant) probability measure, absolutely continuous with respect to Lebesgue measure on [0,1]; reason: Section 5, p. 10 (PDF 11): measures are probability measures and absolutely continuous means w.r.t. Lebesgue; the parenthetical ergodicity is a hypothesis
--   - reading: support (the smallest closed set of full measure, p. 10) → Mathlib Measure.support: points all of whose neighbourhoods have positive measure; reason: on [0,1] these coincide
--   - encoding: Borel measures on [0,1] and Lebesgue measure on [0,1] → measures on the subtype unitInterval = Icc 0 1, with volume the restricted Lebesgue measure; reason: same σ-algebra and same measures; f_MW is the restriction fMWI of the real formula, which maps [0,1] into itself
--   - encoding: f : [0,1] → [0,1] → f : ℝ → ℝ mapping [0,1] into itself, with smoothness and derivatives taken within [0,1] and the measure-theoretic map its restriction to [0,1]; reason: every map of [0,1] extends to ℝ, and the statement only uses f on [0,1]
-- source:
--   arXiv:2607.21805v1, Proposition 4.4, p. 7 (PDF 8)

import Mathlib
import Definitions.hex_b3.hex_9d.Def_NatInvMeasMWU_Interval

set_option autoImplicit false

open MeasureTheory

namespace NatInvMeasMWU

/-- **Proposition 4.4** (arXiv:2607.21805v1, p. 7 (PDF 8)). Let `f : [0,1] → [0,1]` be a smooth
multimodal map with negative Schwarzian derivative and non-degenerate critical points, and let
`μ` be an ergodic `f`-invariant Borel probability measure on `[0,1]` that is absolutely continuous
with respect to Lebesgue measure. Then the support of `μ` is a cycle of intervals. -/
theorem proposition_4_4 (f : ℝ → ℝ) (hf : IsSmoothMultimodalNegSchwarzian f)
    (μ : Measure unitInterval) [IsProbabilityMeasure μ] (hac : μ ≪ volume)
    (herg : Ergodic (hf.mapsTo.restrict f unitInterval unitInterval) μ) :
    IsCycleOfIntervals f (Subtype.val '' μ.support) := by sorry

end NatInvMeasMWU
