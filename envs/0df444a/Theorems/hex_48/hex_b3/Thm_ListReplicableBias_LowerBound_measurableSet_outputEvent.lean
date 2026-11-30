-- Prove2me | Theorems.hex_48.hex_b3.Thm_ListReplicableBias_LowerBound_measurableSet_outputEvent
-- name    : ListReplicableBias.LowerBound.measurableSet_outputEvent
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T21:00:21.476887+00:00
-- url     : https://prove2.me/theorems/48b3a0a7-5039-5ec6-8051-f41e5e0caeb7
-- title:
--   Output events of a sampling algorithm are measurable
-- statement:
--   Let $A$ be an adaptive $N$-toss sampling algorithm with seed space $\Omega$ and output map $Y=\mathrm{out}(w,x)\in\mathbb R^d\cup\{\bot\}$, measurable in the seed $w$ for every outcome string $x\in\{0,1\}^N$. For every measurable set $S$ of outputs (Borel vectors together with the isolated failure point $\bot$), the transcript event
--
--   $$
--   \{(w,x)\in\Omega\times\{0,1\}^N:\ \mathrm{out}(w,x)\in S\}
--   $$
--
--   is measurable.
--
--   This makes every output probability $\Pr_p(Y\in S)$ used in the source (Definition 3.3 and Appendix B) a probability of a measurable event, so that additivity can be used for disjoint output events.
-- source:
--   Chen–Bastan–Pavan–Vinodchandran, The Price of List Replicability: Tight Bounds for Bias Estimation, STOC 2027 submission #681, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/681.pdf, §3.2 (PDF p. 3) and Appendix B (PDF pp. 14–15)

import Mathlib
import Definitions.hex_a7.hex_69.Def_ListReplicableBias_LowerBound_ListReplicability

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace ListReplicableBias.LowerBound

/-- Output events {Y ∈ S} are measurable transcript events, §3.2 and Appendix B. -/
theorem measurableSet_outputEvent {d N : ℕ} (A : SamplingAlgorithm d N)
    (S : Set (Option (Fin d → ℝ))) (hS : MeasurableSet S) :
    MeasurableSet {z : A.Ω × (Fin N → Bool) | A.out z.1 z.2 ∈ S} := by sorry

end ListReplicableBias.LowerBound
