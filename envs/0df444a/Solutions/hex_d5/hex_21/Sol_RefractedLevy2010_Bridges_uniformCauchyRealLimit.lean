-- Prove2me | solution 1 for RefractedLevy2010.Bridges.uniformCauchyRealLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T10:14:57.785111+00:00
-- url     : https://prove2.me/submissions/00c92b7c-0e92-409a-8312-eb73022417ad

import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Instances.Real.Lemmas

open Filter Set
open scoped Topology

theorem solution {α : Type*} (F : ℕ → α → ℝ) (s : Set α)
    (h : ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ x ∈ s,
      |F m x - F n x| < ε) :
    ∃ f : α → ℝ, (∀ x ∈ s, Tendsto (fun n => F n x) atTop (𝓝 (f x))) ∧
      ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ s, |F n x - f x| < ε := by
  classical
  have H (x : α) (hx : x ∈ s) : ∃ l : ℝ, Tendsto (fun n => F n x) atTop (𝓝 l) := by
    apply cauchySeq_tendsto_of_complete
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun m hm n hn => by simpa only [Real.dist_eq] using hN m hm n hn x hx⟩
  let f : α → ℝ := fun x => if hx : x ∈ s then (H x hx).choose else 0
  have hf : ∀ x ∈ s, Tendsto (fun n => F n x) atTop (𝓝 (f x)) := by
    intro x hx
    simpa only [f, dif_pos hx] using (H x hx).choose_spec
  refine ⟨f,hf,?_⟩
  intro ε hε
  obtain ⟨N,hN⟩ := h (ε/2) (half_pos hε)
  refine ⟨N,?_⟩
  intro n hn x hx
  have Hlim : Tendsto (fun m => |F n x - F m x|) atTop (𝓝 |F n x - f x|) :=
    (tendsto_const_nhds.sub (hf x hx)).abs
  have Hbound : |F n x - f x| ≤ ε/2 :=
    le_of_tendsto Hlim (eventually_atTop.2 ⟨N, fun m hm => (hN n hn m hm x hx).le⟩)
  exact Hbound.trans_lt (half_lt_self hε)
