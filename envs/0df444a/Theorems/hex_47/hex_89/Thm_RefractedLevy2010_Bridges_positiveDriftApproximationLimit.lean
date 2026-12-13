-- Prove2me | Theorems.hex_47.hex_89.Thm_RefractedLevy2010_Bridges_positiveDriftApproximationLimit
-- name    : RefractedLevy2010.Bridges.positiveDriftApproximationLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T10:59:33.5724+00:00
-- url     : https://prove2.me/theorems/4789bb52-f182-5928-bdb2-1b6e969362d8
-- title:
--   Hard refraction exists as the limit of true approximate finite-jump solutions
-- statement:
--   Uniform stability gives pathwise limits of solutions. The positive driver derivative and capped regulator give zero threshold occupation, so dominated convergence identifies the limiting equation.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open MeasureTheory Filter Set
open scoped Topology

noncomputable section

theorem RefractedLevy2010.Bridges.positiveDriftApproximationLimit (d δ b : ℝ) (hδ : 0 ≤ δ) (hd : δ < d)
    (F : ℝ → ℝ) (Fn U : ℕ → ℝ → ℝ)
    (hU : ∀ n, Measurable (U n))
    (hF : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), HasDerivAt F d t)
    (hlim : ∀ T ≥ (0 : ℝ), TendstoUniformlyOn Fn F atTop (Icc 0 T))
    (heq : ∀ n t, 0 ≤ t → U n t = Fn n t - δ *
      ∫ s in (0 : ℝ)..t, if b < U n s then (1 : ℝ) else 0) :
    ∃ V : ℝ → ℝ, Measurable V ∧ (∀ t ≥ 0, Tendsto (fun n => U n t) atTop (𝓝 (V t))) ∧
      (∀ t ≥ 0, V t = F t - δ * ∫ s in (0 : ℝ)..t, if b < V s then (1 : ℝ) else 0) ∧
      (∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), V t ≠ b)  := by sorry
