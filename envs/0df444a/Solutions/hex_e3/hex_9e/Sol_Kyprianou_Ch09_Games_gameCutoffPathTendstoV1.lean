-- Prove2me | solution 1 for Kyprianou.Ch09.Games.gameCutoffPathTendstoV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T18:43:07.149393+00:00
-- url     : https://prove2.me/submissions/191290e3-4449-4330-80af-ea5fe685e687

import Definitions.hex_8c.hex_2c.Def_Kyprianou_Ch09_GameCutoff
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Order.Filter.AtTopBot.Archimedean

set_option autoImplicit false

open Filter Topology
open scoped NNReal

open Kyprianou.Ch09.Games
/-- A pathwise cutoff is eventually constant unless both stops are infinite.
At double infinity the cutoff convergence must be supplied explicitly. -/
theorem solution (low high cut : ℝ≥0 → ℝ)
    (terminal : ℝ) (τ σ : WithTop ℝ≥0)
    (ht : τ = ⊤ → σ = ⊤ → Tendsto (fun n : ℕ => cut n) atTop (𝓝 terminal)) :
    Tendsto (cappedGamePayoff low high cut τ σ) atTop
      (𝓝 (pathGamePayoff low high terminal τ σ)) := by
  obtain h | h := le_or_gt τ σ
  · rcases eq_or_ne τ ⊤ with htτ | htτ
    · have htσ : σ = ⊤ := top_unique (htτ ▸ h)
      subst τ
      subst σ
      have hE : cappedGamePayoff low high cut ⊤ ⊤ = fun n : ℕ => cut n := by
        funext n
        rw [cappedGamePayoff, if_neg (fun h => WithTop.coe_ne_top (top_unique h.2)),
          if_neg (fun h => (lt_irrefl _ h.1))]
      have hR : pathGamePayoff low high terminal ⊤ ⊤ = terminal := by
        rw [pathGamePayoff, if_pos ⟨rfl,rfl⟩]
      rw [hE,hR]
      exact ht rfl rfl
    · lift τ to ℝ≥0 using htτ
      obtain ⟨N, hN⟩ := exists_nat_ge (τ : ℝ)
      have hN' : τ ≤ (N : ℝ≥0) := hN
      rw [show pathGamePayoff low high terminal (↑τ) σ = low τ by
        rw [pathGamePayoff, if_neg (fun htop => WithTop.coe_ne_top htop.1),
          if_pos h, WithTop.untopD_coe]]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop N] with n hn
      have hn' : τ ≤ (n : ℝ≥0) := hN'.trans (by exact_mod_cast hn)
      rw [cappedGamePayoff, if_pos ⟨h, WithTop.coe_le_coe.mpr hn'⟩, WithTop.untopD_coe]
  · have htσ : σ ≠ ⊤ := ne_top_of_lt h
    lift σ to ℝ≥0 using htσ
    obtain ⟨N, hN⟩ := exists_nat_ge (σ : ℝ)
    have hN' : σ ≤ (N : ℝ≥0) := hN
    rw [show pathGamePayoff low high terminal τ (↑σ) = high σ by
      rw [pathGamePayoff, if_neg (fun htop => WithTop.coe_ne_top htop.2),
        if_neg (not_le_of_gt h), WithTop.untopD_coe]]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : σ ≤ (n : ℝ≥0) := hN'.trans (by exact_mod_cast hn)
    rw [cappedGamePayoff, if_neg (fun hh => not_le_of_gt h hh.1),
      if_pos ⟨h, WithTop.coe_le_coe.mpr hn'⟩, WithTop.untopD_coe]

