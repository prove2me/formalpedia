-- Prove2me | solution 1 for Kyprianou.Ch05.summableSignedPrefixCompactRangeNullV1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T18:22:24.948048+00:00
-- url     : https://prove2.me/submissions/0c76e531-21af-4163-b0f7-528c3222a1ad

import Mathlib
open MeasureTheory Set Function Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    (j : ℝ≥0 → ℝ) (hj : Summable (fun s => |j s|)) (T : ℝ≥0) :
    volume (closure ((fun t => ∑' s, if s ≤ t then j s else 0) '' Icc 0 T)) = 0 := by
  set F : ℝ≥0 → ℝ := fun t => ∑' s, if s ≤ t then j s else 0 with hF
  have hjs : Summable j := hj.of_abs
  have hsumj : ∀ p : ℝ≥0 → Prop, ∀ [DecidablePred p], Summable (fun s => if p s then j s else 0) := by
    intro p _
    refine Summable.of_norm_bounded hj (fun s => ?_)
    by_cases h : p s <;> simp [h]
  have hsuma : ∀ p : ℝ≥0 → Prop, ∀ [DecidablePred p], Summable (fun s => if p s then |j s| else 0) := by
    intro p _
    refine Summable.of_norm_bounded hj (fun s => ?_)
    by_cases h : p s <;> simp [h]
  -- difference
  have hdiff : ∀ t t', t ≤ t' → |F t' - F t| ≤ ∑' s, if t < s ∧ s ≤ t' then |j s| else 0 := by
    intro t t' htt
    have h1 : F t' = F t + ∑' s, if t < s ∧ s ≤ t' then j s else 0 := by
      rw [hF]; simp only
      rw [← Summable.tsum_add (hsumj (fun s => s ≤ t)) (hsumj (fun s => t < s ∧ s ≤ t'))]
      congr 1; ext s
      by_cases h1 : s ≤ t
      · have : s ≤ t' := h1.trans htt
        simp [h1, this, not_lt.2 h1]
      · by_cases h2 : s ≤ t'
        · simp [h1, h2, not_le.1 h1]
        · simp [h1, h2]
    rw [h1, add_sub_cancel_left]
    calc |∑' s, if t < s ∧ s ≤ t' then j s else 0|
        = ‖∑' s, if t < s ∧ s ≤ t' then j s else 0‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' s, ‖if t < s ∧ s ≤ t' then j s else 0‖ := norm_tsum_le_tsum_norm (hsumj _).norm
      _ = _ := by
        congr 1; ext s
        by_cases h : t < s ∧ s ≤ t' <;> simp [h]
  have key : ∀ ε : ℝ, 0 < ε → volume (closure (F '' Icc 0 T)) ≤ ENNReal.ofReal (2 * ε) := by
    intro ε hε
    obtain ⟨S, hS⟩ : ∃ S : Finset ℝ≥0, ∑' s, (if s ∈ S then 0 else |j s|) < ε := by
      have h := (tendsto_tsum_compl_atTop_zero (fun s => |j s|))
      have := (h.eventually (gt_mem_nhds hε)).exists
      obtain ⟨S, hS⟩ := this
      refine ⟨S, ?_⟩
      have e := tsum_subtype ({x | x ∉ S} : Set ℝ≥0) (fun s => |j s|)
      have e2 : ∑' s, (if s ∈ S then 0 else |j s|) = ∑' x : {x // x ∉ S}, |j x| := by
        refine Eq.trans ?_ e.symm
        congr 1; ext s
        by_cases h : s ∈ S <;> simp [h, Set.indicator]
      rw [e2]; exact hS
    let P : Finset ℝ≥0 → Set ℝ≥0 := fun A => {t | t ∈ Icc 0 T ∧ S.filter (· ≤ t) = A}
    let cond : Finset ℝ≥0 → ℝ≥0 → Prop := fun A s =>
      s ∉ S ∧ ∃ t ∈ P A, ∃ t' ∈ P A, t < s ∧ s ≤ t'
    classical
    let w : Finset ℝ≥0 → ℝ := fun A => ∑' s, if cond A s then |j s| else 0
    have hw0 : ∀ A, 0 ≤ w A := fun A => tsum_nonneg (fun s => by
      by_cases h : cond A s <;> simp [h])
    have hcond : ∀ A s, cond A s → S.filter (· ≤ s) = A := by
      rintro A s ⟨hsS, t, ⟨_, ht⟩, t', ⟨_, ht'⟩, h1, h2⟩
      apply Finset.Subset.antisymm
      · rw [← ht']
        intro x hx; simp only [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, hx.2.trans h2⟩
      · rw [← ht]
        intro x hx; simp only [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, hx.2.trans h1.le⟩
    have hwsum : ∑ A ∈ S.powerset, w A ≤ ε := by
      have : ∑ A ∈ S.powerset, w A = ∑' s, ∑ A ∈ S.powerset, (if cond A s then |j s| else 0) := by
        rw [Summable.tsum_finsetSum]
        intro A _; exact hsuma _
      rw [this]
      refine lt_of_le_of_lt ?_ hS |>.le
      refine Summable.tsum_le_tsum (fun s => ?_) (summable_sum (fun A _ => hsuma _)) ?_
      · by_cases hs : s ∈ S
        · simp only [hs, if_true]
          apply le_of_eq; apply Finset.sum_eq_zero
          intro A _; simp [cond, hs]
        · simp only [hs, if_false]
          rw [← Finset.sum_filter]
          have hc : (S.powerset.filter (fun A => cond A s)).card ≤ 1 := by
            rw [Finset.card_le_one]
            intro A hA B hB
            have := hcond A s (Finset.mem_filter.1 hA).2
            have := hcond B s (Finset.mem_filter.1 hB).2
            simp_all
          rw [Finset.sum_const]
          rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hc with h | h <;> simp [h, abs_nonneg]
      · have := hsuma (fun s => s ∉ S)
        refine this.congr (fun s => ?_)
        by_cases h : s ∈ S <;> simp [h]
    -- cover
    let x0 : Finset ℝ≥0 → ℝ := fun A => if h : (P A).Nonempty then F h.some else 0
    have hpiece : ∀ A, F '' P A ⊆ Metric.closedBall (x0 A) (w A) := by
      rintro A y ⟨t, ht, rfl⟩
      have hne : (P A).Nonempty := ⟨t, ht⟩
      simp only [x0, hne, dif_pos]
      rw [Metric.mem_closedBall, Real.dist_eq]
      have hb : ∀ u v, u ∈ P A → v ∈ P A → u ≤ v → |F v - F u| ≤ w A := by
        intro u v hu hv huv
        refine (hdiff u v huv).trans (Summable.tsum_le_tsum (fun s => ?_) (hsuma _) (hsuma _))
        by_cases h : u < s ∧ s ≤ v
        · have hc : cond A s := by
            refine ⟨?_, u, hu, v, hv, h.1, h.2⟩
            intro hsS
            have : s ∈ S.filter (· ≤ v) := Finset.mem_filter.2 ⟨hsS, h.2⟩
            rw [hv.2, ← hu.2] at this
            have := (Finset.mem_filter.1 this).2
            exact absurd h.1 (not_lt.2 this)
          simp [h, hc]
        · simp only [h, if_false]
          split_ifs <;> simp
      rcases le_total t hne.some with h | h
      · rw [abs_sub_comm]; exact hb _ _ ht hne.some_mem h
      · exact hb _ _ hne.some_mem ht h
    have hsub : F '' Icc 0 T ⊆ ⋃ A ∈ S.powerset, Metric.closedBall (x0 A) (w A) := by
      rintro y ⟨t, ht, hy⟩
      simp only [mem_iUnion]
      refine ⟨S.filter (· ≤ t), Finset.mem_powerset.2 (Finset.filter_subset _ _), ?_⟩
      exact hpiece _ ⟨t, ⟨ht, rfl⟩, hy⟩
    have hcl : IsClosed (⋃ A ∈ S.powerset, Metric.closedBall (x0 A) (w A)) :=
      isClosed_biUnion_finset (fun A _ => Metric.isClosed_closedBall)
    calc volume (closure (F '' Icc 0 T))
        ≤ volume (⋃ A ∈ S.powerset, Metric.closedBall (x0 A) (w A)) :=
          measure_mono (closure_minimal hsub hcl)
      _ ≤ ∑ A ∈ S.powerset, volume (Metric.closedBall (x0 A) (w A)) := measure_biUnion_finset_le _ _
      _ = ∑ A ∈ S.powerset, ENNReal.ofReal (2 * w A) := by
          apply Finset.sum_congr rfl; intro A _; rw [Real.volume_closedBall]
      _ = ENNReal.ofReal (∑ A ∈ S.powerset, 2 * w A) := by
          rw [ENNReal.ofReal_sum_of_nonneg]; intro A _; linarith [hw0 A]
      _ ≤ ENNReal.ofReal (2 * ε) := by
          apply ENNReal.ofReal_le_ofReal
          rw [← Finset.mul_sum]; linarith
  apply le_antisymm _ bot_le
  apply ENNReal.le_of_forall_pos_le_add
  intro e he _
  have := key (e / 2) (by exact_mod_cast half_pos he)
  refine this.trans ?_
  rw [show 2 * ((e:ℝ) / 2) = e by ring]
  simp
