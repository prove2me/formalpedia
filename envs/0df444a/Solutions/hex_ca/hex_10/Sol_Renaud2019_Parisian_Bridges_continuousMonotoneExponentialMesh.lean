-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.continuousMonotoneExponentialMesh
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:51:44.657746+00:00
-- url     : https://prove2.me/submissions/52b88782-7f6e-456f-9237-48c7c247998a

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

open Filter Set
open scoped NNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

/-- The sums of squared exponential relative increments of a continuous
increasing path on a uniform mesh converge to zero; its total increasing
exponential variation also bounds every such sum. -/
theorem solution (f : ℝ≥0 → ℝ) (hf : Continuous f) (hm : Monotone f) (h0 : f 0 = 0) :
    let t (n i : ℕ) : ℝ≥0 := (i : ℝ≥0)/(n+1 : ℝ≥0)
    let S (n : ℕ) := ∑ i ∈ Finset.range (n+1), (Real.exp (f (t n (i+1))-f (t n i))-1)^2
    (∀ n, S n ≤ (Real.exp (f 1)-1)^2) ∧ Tendsto S atTop (𝓝 0) := by
  let t (n i : ℕ) : ℝ≥0 := (i : ℝ≥0)/(n+1 : ℝ≥0)
  let A (n i : ℕ) := Real.exp (f (t n (i+1))-f (t n i))-1
  let F (z : ℝ≥0) := Real.exp (f z)
  let B (n i : ℕ) := F (t n (i+1))-F (t n i)
  let S (n : ℕ) := ∑ i ∈ Finset.range (n+1), (A n i)^2
  let c := F 1-1
  have hT (n i : ℕ) : t n i ≤ t n (i+1) := by
    dsimp [t]
    gcongr
    omega
  have hA0 (n i : ℕ) : 0 ≤ A n i := by
    exact sub_nonneg.mpr (Real.one_le_exp_iff.mpr (sub_nonneg.mpr (hm (hT n i))))
  have hAB (n i : ℕ) : A n i ≤ B n i := by
    have hF0 : 1 ≤ F (t n i) := Real.one_le_exp_iff.mpr (h0 ▸ hm (show 0 ≤ t n i from zero_le))
    have he : B n i = F (t n i)*A n i := by
      dsimp [B,F,A]
      rw [mul_sub,mul_one,←Real.exp_add]
      ring_nf
    rw [he]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hF0 (hA0 n i)
  have hB (n : ℕ) : ∑ i ∈ Finset.range (n+1), B n i = c := by
    dsimp [B,c]
    rw [Finset.sum_range_sub (fun i => F (t n i))]
    simp [F,t,h0]
  have hc : 0 ≤ c := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (h0 ▸ hm (show (0 : ℝ≥0) ≤ 1 from zero_le)))
  have hA (n : ℕ) : ∑ i ∈ Finset.range (n+1), A n i ≤ c := by
    rw [←hB n]
    exact Finset.sum_le_sum (fun i _ => hAB n i)
  have hbound (n : ℕ) (u : ℝ) (hu : 0 ≤ u) (h : ∀ i < n+1, A n i ≤ u) : S n ≤ u*c := by
    calc
      S n ≤ ∑ i ∈ Finset.range (n+1), u*A n i := by
        apply Finset.sum_le_sum
        intro i hi
        rw [sq]
        exact mul_le_mul_of_nonneg_right (h i (Finset.mem_range.mp hi)) (hA0 n i)
      _ ≤ u*c := by rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hA n) hu
  refine ⟨fun n => ?_,?_⟩
  · rw [sq]
    apply hbound n c hc
    intro i hi
    exact (Finset.single_le_sum (fun j _ => hA0 n j) (Finset.mem_range.mpr hi)).trans (hA n)
  · have hUC : UniformContinuousOn F (Icc (0 : ℝ≥0) 1) :=
      isCompact_Icc.uniformContinuousOn_of_continuous ((Real.continuous_exp.comp hf).continuousOn)
    rw [Metric.uniformContinuousOn_iff] at hUC
    rw [Metric.tendsto_nhds]
    intro ε hε
    let d := ε/(c+1)
    have hd : 0 < d := div_pos hε (by linarith)
    obtain ⟨δ,hδ,hU⟩ := hUC d hd
    have hStep : Tendsto (fun n : ℕ => (1 : ℝ)/(n+1 : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [hStep.eventually (Iio_mem_nhds hδ)] with n hn
    have hn' : 1/(n+1 : ℝ) < δ := hn
    have hmem (i : ℕ) (hi : i ≤ n+1) : t n i ∈ Icc (0 : ℝ≥0) 1 := by
      refine ⟨zero_le,?_⟩
      dsimp [t]
      exact (div_le_one (by positivity)).mpr (by exact_mod_cast hi)
    have hterm (i : ℕ) (hi : i < n+1) : A n i ≤ d := by
      have H := hU (t n i) (hmem i hi.le) (t n (i+1)) (hmem _ (by omega))
      have hdist : dist (t n i) (t n (i+1)) = 1/(n+1 : ℝ) := by
        rw [NNReal.dist_eq,abs_of_nonpos (sub_nonpos.mpr (show (t n i : ℝ) ≤ (t n (i+1) : ℝ) by exact_mod_cast hT n i))]
        push_cast [t]
        ring
      rw [hdist] at H
      have ha := H hn'
      rw [dist_comm,Real.dist_eq,abs_of_nonneg ((hA0 n i).trans (hAB n i))] at ha
      exact (hAB n i).trans ha.le
    have hSb := hbound n d hd.le hterm
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    refine hSb.trans_lt ?_
    dsimp [d]
    field_simp [show c+1 ≠ 0 by positivity]
    nlinarith
