-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.m4DyadicPhysicalGridHorizon
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T03:07:48.262876+00:00
-- url     : https://prove2.me/submissions/288cc620-9d3c-411b-92bd-2cdfd03230b9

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
  obtain ⟨M, hM⟩ : ∃ M : ℕ, b < M := ENNReal.exists_nat_gt hb.ne
  filter_upwards [eventually_ge_atTop M] with n hn k hk
  have h0 : ((M:ℕ) : ℝ≥0∞) ≤ ((n+1:ℕ) : ℝ≥0∞) := by exact_mod_cast (by omega : M ≤ n+1)
  have h1 : (((k:ℝ≥0)/(2:ℝ≥0)^n : ℝ≥0) : ℝ≥0∞) < ((n+1:ℕ) : ℝ≥0∞) := hk.trans (hM.trans_le h0)
  have h2 : ((k:ℝ≥0)/(2:ℝ≥0)^n) < ((n+1:ℕ) : ℝ≥0) := by exact_mod_cast h1
  have hpos : (0:ℝ≥0) < 2^n := by positivity
  rw [div_lt_iff₀ hpos] at h2
  exact_mod_cast h2
#print axioms solution
