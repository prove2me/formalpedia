-- Prove2me | solution 2 for Renaud2019.Parisian.Bridges.m4DyadicPhysicalGridHorizon
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:08:10.609774+00:00
-- url     : https://prove2.me/submissions/4d752bd6-3fc7-41c6-87c0-5a35fb3c383c

import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic

open Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Truncating the dyadic grid at (n+1) physical time units still
eventually contains every bounded relative payout time. -/
theorem solution (b : ℝ≥0∞) (hb : b < ⊤) :
    ∀ᶠ n in atTop, ∀ k : ℕ, (((k:ℝ≥0)/(2:ℝ≥0)^n:ℝ≥0):ℝ≥0∞) < b →
      k < (n+1)*(2:ℕ)^n := by
  obtain ⟨N,hN⟩ := exists_nat_ge b.toNNReal
  filter_upwards [eventually_ge_atTop N] with n hn
  intro k hk
  let m := (n+1)*(2:ℕ)^n
  have he : (m:ℝ≥0)/(2:ℝ≥0)^n = (n:ℝ≥0)+1 := by
    dsimp [m]
    push_cast
    exact mul_div_cancel_right₀ _ (by positivity)
  have hnr : b.toNNReal ≤ (n:ℝ≥0)+1 := hN.trans
    ((by exact_mod_cast hn : (N:ℝ≥0) ≤ (n:ℝ≥0)).trans (le_self_add))
  by_contra! hkn
  have hm : b.toNNReal ≤ (k:ℝ≥0)/(2:ℝ≥0)^n := by
    rw [←he] at hnr
    exact hnr.trans (div_le_div_of_nonneg_right (by exact_mod_cast hkn) zero_le)
  exact hk.not_ge (by
    rw [←ENNReal.coe_toNNReal hb.ne]
    exact ENNReal.coe_le_coe.mpr hm)
