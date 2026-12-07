-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.rational_left_seam_limit
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-07T21:12:55.713114+00:00
-- url     : https://prove2.me/submissions/e6b04ffc-539f-43dc-a051-cb2357979ab3

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Linarith

open Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (f : ℝ≥0 → ℝ) (a : ℝ≥0) (v : ℝ)
    (hRight : ∀ t < a, ContinuousWithinAt f (Ici t) t) :
    (∀ n : ℕ, ∃ m : ℕ, ∀ q : ℚ,
      (a : ℝ) - 1 / ((m : ℝ)+1) < (Real.toNNReal (q : ℝ) : ℝ) →
      Real.toNNReal (q : ℝ) < a →
      dist (f (Real.toNNReal (q : ℝ))) v ≤ 1 / ((n : ℝ)+1)) ↔
    Tendsto f (𝓝[<] a) (𝓝 v) := by
  constructor
  · intro H
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨m, hm⟩ := H n
    have hmpos : (0:ℝ) < 1 / ((m:ℝ)+1) := Nat.one_div_pos_of_nat
    refine ⟨1 / ((m:ℝ)+1), hmpos, fun x hx hxd => ?_⟩
    have hxa : x < a := hx
    have hlow : (a:ℝ) - 1/((m:ℝ)+1) < x := by
      rw [NNReal.dist_eq] at hxd
      have := abs_lt.mp hxd; linarith
    suffices hs : dist (f x) v ≤ 1/((n:ℝ)+1) by linarith
    have hxa' : (x:ℝ) < a := hxa
    have hq : ∀ k : ℕ, ∃ q : ℚ, (x:ℝ) < q ∧ (q:ℝ) < min (a:ℝ) (x + 1/((k:ℝ)+1)) := fun k =>
      exists_rat_btwn (lt_min hxa' (by have : (0:ℝ) < 1/((k:ℝ)+1) := Nat.one_div_pos_of_nat; linarith))
    choose q hq1 hq2 using hq
    have hcoe : ∀ k, ((Real.toNNReal (q k : ℝ)) : ℝ) = q k := fun k =>
      Real.coe_toNNReal _ (le_trans x.2 (hq1 k).le)
    have htend : Tendsto (fun k => Real.toNNReal (q k : ℝ)) atTop (𝓝[≥] x) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_, Eventually.of_forall fun k => ?_⟩
      · rw [← NNReal.tendsto_coe]
        simp only [hcoe]
        apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (h := fun k : ℕ => (x:ℝ) + 1/((k:ℝ)+1))
        · have h0 : Tendsto (fun k : ℕ => (x:ℝ) + 1/((k:ℝ)+1)) atTop (𝓝 ((x:ℝ) + 0)) :=
            tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
          rw [add_zero] at h0; exact h0
        · intro k; exact (hq1 k).le
        · intro k; exact (hq2 k).le.trans (min_le_right _ _)
      · show x ≤ Real.toNNReal (q k)
        rw [← NNReal.coe_le_coe, hcoe]; exact (hq1 k).le
    have hfx := (hRight x hxa).tendsto.comp htend
    apply le_of_tendsto (hfx.dist tendsto_const_nhds)
    apply Eventually.of_forall; intro k
    apply hm (q k)
    · rw [hcoe]; linarith [hq1 k]
    · rw [← NNReal.coe_lt_coe, hcoe]; exact (hq2 k).trans_le (min_le_left _ _)
  · intro H n
    rw [Metric.tendsto_nhdsWithin_nhds] at H
    obtain ⟨δ, hδ, hH⟩ := H (1/((n:ℝ)+1)) Nat.one_div_pos_of_nat
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
    refine ⟨m, fun q h1 h2 => (hH h2 ?_).le⟩
    have h2' : ((Real.toNNReal (q:ℝ)) : ℝ) < a := h2
    rw [NNReal.dist_eq, abs_lt]; constructor <;> linarith
