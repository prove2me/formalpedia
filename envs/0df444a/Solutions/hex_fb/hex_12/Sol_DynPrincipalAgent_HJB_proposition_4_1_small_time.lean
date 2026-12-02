-- Prove2me | solution 1 for DynPrincipalAgent.HJB.proposition_4_1_small_time
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:07:52.087337+00:00
-- url     : https://prove2.me/submissions/8dc0d8b2-6f40-49c1-9b73-92b10dbc9d13

import Mathlib

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace DynPrincipalAgent.HJB
namespace Q41c

/-- **Last step of the proof of Proposition 4.1.** For a process `J` with almost surely continuous
paths on `[t, T]` (`t < T`), the probability that `J` drops by at least `c > 0` below its value at `t`
within time `h` tends to `0` as `h → 0`. -/
theorem small_time {Ω : Type} [MeasurableSpace Ω] (Q : Measure Ω) [IsFiniteMeasure Q]
    (J : ℝ≥0 → Ω → ℝ) (hJm : ∀ s, AEMeasurable (J s) Q) (t T : ℝ≥0) (htT : t < T)
    (hcont : ∀ᵐ ω ∂Q, ContinuousOn (fun s => J s ω) (Icc t T)) (c : ℝ) (hc : 0 < c) :
    Tendsto (fun h : ℝ≥0 => Q {ω | ∃ s ∈ Icc t (t + h), J s ω - J t ω ≤ -c}) (𝓝 0) (𝓝 0) := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  set N := {ω | ¬ ContinuousOn (fun s => J s ω) (Icc t T)} with hN
  have hN0 : Q N = 0 := by
    have := hcont; rw [ae_iff] at this; exact this
  -- measurable approximations
  set B : ℝ≥0 → Set Ω := fun r => ⋃ q ∈ D ∩ Ioo t (t + r), {ω | J q ω - J t ω < -c / 2} with hB
  have hBm : ∀ r, NullMeasurableSet (B r) Q := by
    intro r
    refine NullMeasurableSet.biUnion (hDc.mono inter_subset_left) (fun q _ => ?_)
    exact nullMeasurableSet_lt ((hJm q).sub (hJm t)) aemeasurable_const
  have hBmono : Monotone B := by
    intro r r' hrr' ω hω
    simp only [hB, mem_iUnion] at hω ⊢
    obtain ⟨q, ⟨hqD, hq1, hq2⟩, hq⟩ := hω
    exact ⟨q, ⟨hqD, hq1, lt_of_lt_of_le hq2 (add_le_add le_rfl hrr')⟩, hq⟩
  -- Step 1: the drop event is contained in `B h ∪ N` when `t + h ≤ T`
  have hsub : ∀ h : ℝ≥0, t + h ≤ T →
      {ω | ∃ s ∈ Icc t (t + h), J s ω - J t ω ≤ -c} ⊆ B h ∪ N := by
    intro h hh ω ⟨s, hs, hJs⟩
    by_cases hω : ω ∈ N
    · exact Or.inr hω
    left
    have hco : ContinuousOn (fun s => J s ω) (Icc t T) := by simpa [hN] using hω
    have hts : t < s := by
      rcases eq_or_lt_of_le hs.1 with h1 | h1
      · subst h1; simp only [sub_self] at hJs; linarith
      · exact h1
    have hsT : s ∈ Icc t T := ⟨hs.1, hs.2.trans hh⟩
    have hcs : ContinuousWithinAt (fun s => J s ω - J t ω) (Icc t T) s :=
      (hco s hsT).sub continuousWithinAt_const
    have hnb : {u | J u ω - J t ω < -c / 2} ∈ 𝓝[Icc t T] s :=
      hcs (Iio_mem_nhds (by linarith))
    obtain ⟨O, hO, hsO, hOsub⟩ := mem_nhdsWithin.1 hnb
    have hcl : s ∈ closure (Ioo t s) := by
      rw [closure_Ioo (ne_of_lt hts)]; exact ⟨hts.le, le_rfl⟩
    obtain ⟨u, huO, hu⟩ := mem_closure_iff.1 hcl O hO hsO
    obtain ⟨q, hqD, hqO, hq⟩ := hDd.exists_mem_open (hO.inter isOpen_Ioo) ⟨u, huO, hu⟩
    have hqI : q ∈ Icc t T := ⟨hq.1.le, (hq.2.le.trans hs.2).trans hh⟩
    have hJq : J q ω - J t ω < -c / 2 := hOsub ⟨hqO, hqI⟩
    simp only [hB, mem_iUnion]
    exact ⟨q, ⟨hqD, hq.1, lt_of_lt_of_le hq.2 hs.2⟩, hJq⟩
  -- Step 2: `⋂ B (1/(m+1)) ⊆ N`
  set r : ℕ → ℝ≥0 := fun m => 1 / ((m : ℝ≥0) + 1) with hr
  have hrpos : ∀ m, 0 < r m := fun m => by simp [hr]
  have hranti : Antitone r := by
    intro m m' hmm'
    simp only [hr]
    gcongr
  have hBr : Antitone (fun m => B (r m)) := fun m m' hmm' => hBmono (hranti hmm')
  have hinter : (⋂ m, B (r m)) ⊆ N := by
    intro ω hω
    by_contra hωN
    have hco : ContinuousOn (fun s => J s ω) (Icc t T) := by simpa [hN] using hωN
    have hct : ContinuousWithinAt (fun s => J s ω - J t ω) (Icc t T) t :=
      (hco t ⟨le_rfl, htT.le⟩).sub continuousWithinAt_const
    have hnb : {u | -c / 2 < J u ω - J t ω} ∈ 𝓝[Icc t T] t :=
      hct (Ioi_mem_nhds (by simp; linarith))
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hnb
    -- pick `m` with `r m < ε` and `t + r m ≤ T`
    have hε' : (0 : ℝ≥0) < min ⟨ε, hε.le⟩ (T - t) := lt_min (by exact_mod_cast hε)
      (tsub_pos_of_lt htT)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε'
    have hmB := mem_iInter.1 hω m
    simp only [hB, mem_iUnion] at hmB
    obtain ⟨q, ⟨_, hq1, hq2⟩, hq⟩ := hmB
    have hrm : r m < min ⟨ε, hε.le⟩ (T - t) := by simpa [hr] using hm
    have hqT : q ≤ T := by
      have := lt_of_lt_of_le hrm (min_le_right _ _)
      have h2 : t + r m ≤ T := by
        have := add_le_add_left this.le t
        rwa [tsub_add_cancel_of_le htT.le, add_comm] at this
      exact (hq2.le.trans h2)
    have hqdist : dist q t < ε := by
      have h1 : r m < ⟨ε, hε.le⟩ := lt_of_lt_of_le hrm (min_le_left _ _)
      rw [NNReal.dist_eq]
      have hq1' : (t : ℝ) < q := hq1
      have hq2' : (q : ℝ) < t + r m := by exact_mod_cast hq2
      have h1' : (r m : ℝ) < ε := by exact_mod_cast h1
      rw [abs_of_pos (by linarith)]
      linarith
    have hb : -c / 2 < J q ω - J t ω := hball ⟨Metric.mem_ball.2 hqdist, ⟨hq1.le, hqT⟩⟩
    have hq' : J q ω - J t ω < -c / 2 := hq
    linarith
  have hlim : Tendsto (fun m => Q (B (r m))) atTop (𝓝 0) := by
    have := tendsto_measure_iInter_atTop (μ := Q) (fun m => hBm (r m)) hBr
      ⟨0, measure_ne_top _ _⟩
    rwa [measure_mono_null hinter hN0] at this
  -- Step 3: conclude
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨m, hm⟩ := (ENNReal.tendsto_nhds_zero.1 hlim ε hε).exists
  have hpos : (0 : ℝ≥0) < min (r m) (T - t) := lt_min (hrpos m) (tsub_pos_of_lt htT)
  filter_upwards [Iio_mem_nhds hpos] with h (hh : h < min (r m) (T - t))
  have hh1 : h ≤ r m := (le_of_lt hh).trans (min_le_left _ _)
  have hh2 : t + h ≤ T := by
    have := (le_of_lt hh).trans (min_le_right _ _)
    have := add_le_add_left this t
    rwa [tsub_add_cancel_of_le htT.le, add_comm] at this
  calc Q {ω | ∃ s ∈ Icc t (t + h), J s ω - J t ω ≤ -c} ≤ Q (B h ∪ N) := measure_mono (hsub h hh2)
    _ ≤ Q (B h) + Q N := measure_union_le _ _
    _ = Q (B h) := by rw [hN0, add_zero]
    _ ≤ Q (B (r m)) := measure_mono (hBmono hh1)
    _ ≤ ε := hm

end Q41c
end DynPrincipalAgent.HJB

open DynPrincipalAgent.HJB in
theorem solution {Ω : Type} [MeasurableSpace Ω] (Q : Measure Ω) [IsFiniteMeasure Q]
    (J : ℝ≥0 → Ω → ℝ) (hJm : ∀ s, AEMeasurable (J s) Q) (t T : ℝ≥0) (htT : t < T)
    (hcont : ∀ᵐ ω ∂Q, ContinuousOn (fun s => J s ω) (Icc t T)) (c : ℝ) (hc : 0 < c) :
    Tendsto (fun h : ℝ≥0 => Q {ω | ∃ s ∈ Icc t (t + h), J s ω - J t ω ≤ -c}) (𝓝 0) (𝓝 0) :=
  DynPrincipalAgent.HJB.Q41c.small_time Q J hJm t T htT hcont c hc
