-- Prove2me | solution 1 for Kyprianou.Ch07.rightContinuousVisitsReadOnDenseTimesV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T15:48:28.616193+00:00
-- url     : https://prove2.me/submissions/24b25a14-7e29-411b-b396-86383626a873

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : NNReal → Ω → ℝ)
    (hX : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t)
    (q : ℕ → NNReal) (hq : Dense (Set.range q)) (T : NNReal) (a : ℝ) :
    {w | ∃ t ≥ T, |X t w| < a} =ᵐ[P] {w | ∃ k : ℕ, T ≤ q k ∧ |X (q k) w| < a} := by
  filter_upwards [hX] with w hw
  change (∃ t ≥ T, |X t w| < a) = (∃ k : ℕ, T ≤ q k ∧ |X (q k) w| < a)
  apply propext
  constructor
  · rintro ⟨t,ht,ha⟩
    obtain ⟨δ,hδ,hnear⟩ := Metric.continuousWithinAt_iff.mp (hw t).abs
      (a - |X t w|) (sub_pos.mpr ha)
    obtain ⟨v,⟨k,rfl⟩,htq,hqmin⟩ := hq.exists_between
      (lt_add_of_pos_right t (Real.toNNReal_pos.mpr hδ))
    have hdist : dist (q k) t < δ := by
      rw [NNReal.dist_eq,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast htq.le))]
      have hh : (q k : ℝ) < (t : ℝ) + (δ.toNNReal : ℝ) := by exact_mod_cast hqmin
      rw [Real.coe_toNNReal _ hδ.le] at hh
      linarith
    have hr := hnear (show q k ∈ Ici t from htq.le) hdist
    rw [Real.dist_eq,abs_lt] at hr
    exact ⟨k,ht.trans htq.le,by linarith [hr.2]⟩
  · rintro ⟨k,hT,hk⟩
    exact ⟨q k,hT,hk⟩

