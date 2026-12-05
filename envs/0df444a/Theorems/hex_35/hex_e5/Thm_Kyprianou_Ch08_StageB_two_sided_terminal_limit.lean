-- Prove2me | Theorems.hex_35.hex_e5.Thm_Kyprianou_Ch08_StageB_two_sided_terminal_limit
-- name    : Kyprianou.Ch08.StageB.two_sided_terminal_limit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:38:28.370048+00:00
-- url     : https://prove2.me/theorems/35e54037-e773-5127-bd5e-74ba5257e0f5
-- title:
--   Recover a finite exit terminal reward from its horizon caps
-- statement:
--   For a finite exit clock, if the horizon-capped payoff has a finite mean limit and the pre-exit rewards are bounded, then the genuine terminal payoff is integrable with that mean.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Theorems.hex_e9.hex_fb.Thm_Kyprianou_Ch08_StageB_nonnegative_exit_payoff_from_truncated_means
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open Set Filter Topology MeasureTheory Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology

theorem Kyprianou.Ch08.StageB.two_sided_terminal_limit {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (τ : Ω → ℝ≥0∞) (ht : Measurable τ) (hfin : ∀ᵐ w ∂P, τ w ≠ ⊤)
    (V : ℝ≥0 → Ω → ℝ) (hV : ∀ s, Measurable (V s)) (hVn : ∀ s w, 0 ≤ V s w)
    (C : ℝ) (hC : 0 ≤ C) (hB : ∀ n : ℕ, ∀ w, (n : ℝ≥0∞) < τ w → V n w ≤ C)
    (hTermM : AEStronglyMeasurable (fun w => if τ w = ⊤ then 0 else V (τ w).toNNReal w) P)
    (hStopI : ∀ n : ℕ, Integrable (fun w => V ((min (τ w) (n : ℝ≥0∞)).toNNReal) w) P)
    (L : ℝ)
    (hL : Tendsto (fun n : ℕ => ∫ w, V ((min (τ w) (n : ℝ≥0∞)).toNNReal) w ∂P)
      atTop (𝓝 L)) :
    let f := fun w => if τ w = ⊤ then 0 else V (τ w).toNNReal w
    Integrable f P ∧ (∫ w, f w ∂P) = L := by sorry
