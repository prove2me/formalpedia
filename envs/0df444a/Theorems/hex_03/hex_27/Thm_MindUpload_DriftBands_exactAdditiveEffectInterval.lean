-- Prove2me | Theorems.hex_03.hex_27.Thm_MindUpload_DriftBands_exactAdditiveEffectInterval
-- name    : MindUpload.DriftBands.exactAdditiveEffectInterval
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T03:06:07.546851+00:00
-- url     : https://prove2.me/theorems/0327ec67-4704-52a7-afd8-4c673be8d491
-- title:
--   The exact effect interval in a two-condition benchmark with bounded baseline drift
-- statement:
--   When two experimental conditions are evaluated in different sessions, a change in the baseline may masquerade as a condition effect. Consider an exact additive model on a common time axis. Observation $i$ has time $t_i$, scalar score $y_i$, and label $s_i\in\{0,1\}$. A proposed constant effect $a$ is compatible with the record if some baseline $b:\mathbb R\to\mathbb R$, with $|b(t)-b(u)|\le K|t-u|$ for a prescribed $K\ge0$, satisfies $y_i=b(t_i)+s_i a$ for every observation. Baseline drift is otherwise unrestricted.
--
--   Give an exact characterization: show that $a$ is compatible if and only if both of the following hold. First, for all same-condition pairs, $|y_i-y_j|\le K|t_i-t_j|$. Second, for all pairs with $s_i=1$ and $s_j=0$,
--   $$
--   y_i-y_j-K|t_i-t_j|\le a\le y_i-y_j+K|t_i-t_j|.
--   $$
--   In particular, when both conditions are present in a finite dataset, the effect set is the intersection of all displayed intervals, or empty if any same-condition check fails. Sufficiency requires a baseline defined on all of $\mathbb R$, not only on sampled times, and simultaneous observations are allowed. For example, for control at time 0 with score 2, treatment at time 1 with score 4, and control at time 2 with score 3, the feasible effects at $K=1$ are exactly $[1,2]$.
--
--   This is a deterministic sensitivity analysis for a benchmark with a prespecified bounded drift and constant shift. It is not a statistical confidence interval or a causal identification claim for real biological data. The motivating protocol calls for separating session variation from model comparisons and for fixing evaluation conditions before testing.
-- source:
--   https://mind-upload.com/validation.html

import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith

namespace MindUpload.DriftBands

open scoped NNReal

def adjusted (s : Bool) (y a : ℝ) : ℝ :=
  y - if s then a else 0

theorem exactAdditiveEffectInterval
    {I : Type*} (time score : I → ℝ) (arm : I → Bool) (K : ℝ≥0) (a : ℝ) :
    (∃ b : ℝ → ℝ, LipschitzWith K b ∧
      ∀ i, b (time i) = adjusted (arm i) (score i) a) ↔
    (∀ i j, arm i = arm j →
      |score i - score j| ≤ (K : ℝ) * |time i - time j|) ∧
    (∀ i j, arm i = true → arm j = false →
      score i - score j - (K : ℝ) * |time i - time j| ≤ a ∧
      a ≤ score i - score j + (K : ℝ) * |time i - time j|) := by sorry

end MindUpload.DriftBands
