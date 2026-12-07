-- Prove2me | Theorems.hex_0c.hex_fe.Thm_Kyprianou_Ch10_LampertiRepair_population_absorbs_of_uniform_markov_terminal_rewards
-- name    : Kyprianou.Ch10.LampertiRepair.population_absorbs_of_uniform_markov_terminal_rewards
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T08:47:56.465044+00:00
-- url     : https://prove2.me/theorems/0cfe8520-5b8d-5b2a-8b2f-8b1166ff9567
-- title:
--   Uniform terminal-reward bounds make a boundary absorbing along the actual path
-- statement:
--   Combine right continuity with the first-observation Markov reward bound to pass from rational observations to arbitrary physical times.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.population_absorbs_of_uniform_markov_terminal_rewards {Ω : Type} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (hY : HasBranching Y) (hM : HasPathMarkov Y)
    (hC : StageDPathwise.HasAlmostSureCadlag Y) (x : Time)
    (f g : Mass → Mass) (hf : Measurable f) (hg : Continuous g)
    (hFg : ∀ a, 0 < g a → 0 < f a)
    (ε K : ℚ → ℕ → Mass) (hE : ∀ q n, 0 < ε q n) (hLim : ∀ q, Tendsto (K q) atTop (𝓝 0))
    (hBound : ∀ (q : ℚ) n (s : Time), s < Real.toNNReal (q : ℝ) → ∀ a, g a < ε q n →
      (∫⁻ z, f z ∂extendedTransition Y (Real.toNNReal (q : ℝ)-s) a) ≤ K q n) :
    ∀ᵐ w ∂Y.law x, ∀ s t : Time, s ≤ t → g (Y.process s w) = 0 → g (Y.process t w) = 0 := by sorry
