-- Prove2me | solution 1 for BlottoFPTAS.Main.lemma_5_4
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T15:33:31.153611+00:00
-- url     : https://prove2.me/submissions/db7c1ced-7dfa-41bb-88b2-4bffe2cb11d9

import Mathlib
import Definitions.hex_e7.hex_4c.Def_BlottoFPTAS_Main_Game
import Definitions.hex_01.hex_70.Def_BlottoFPTAS_Main_Thresholds

open MeasureTheory BlottoFPTAS.Main Filter Topology

lemma blotto54_forward {m : ℕ} (T : Fin m → Finset ℝ) (c' : ℝ) (t : Fin m → ℝ)
    (o : Fin m → Bool) (y : Fin m → ℝ) (hy : y ∈ X m c')
    (hmk : ∀ j, Makes (T j) (t j) (o j) (y j)) : Affordable t o c' := by
  have hle : ∀ j, t j ≤ y j := by
    intro j
    have h := hmk j
    unfold Makes at h
    split_ifs at h
    · exact h.2.1.le
    · exact h.symm.le
  have hs : ∑ j, t j ≤ ∑ j, y j := Finset.sum_le_sum fun j _ => hle j
  refine ⟨hs.trans hy.2, ?_⟩
  rintro ⟨j, hj⟩
  have hlt : t j < y j := by
    have h := hmk j
    unfold Makes at h
    rw [if_pos hj] at h
    exact h.2.1
  have : ∑ j, t j < ∑ j, y j :=
    Finset.sum_lt_sum (fun j _ => hle j) ⟨j, Finset.mem_univ _, hlt⟩
  exact this.trans_le hy.2

lemma blotto54_backward {m : ℕ} (T : Fin m → Finset ℝ) (hTnn : ∀ j, ∀ t ∈ T j, 0 ≤ t)
    (c' : ℝ) (t : Fin m → ℝ) (o : Fin m → Bool) (ht : ∀ j, t j ∈ T j)
    (haff : Affordable t o c') : ∃ y ∈ X m c', ∀ j, Makes (T j) (t j) (o j) (y j) := by
  by_cases hopen : ∃ j, o j = true
  · have hs : 0 < c' - ∑ j, t j := sub_pos.2 (haff.2 hopen)
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε * m < c' - ∑ j, t j ∧
        ∀ j, ∀ t' ∈ T j, t j < t' → ε < t' - t j := by
      refine (eventually_mem_nhdsWithin.mono fun ε (h : ε ∈ Set.Ioi (0:ℝ)) => (h : 0 < ε)).and
        (Filter.Eventually.and ?_ ?_)
      · have : Tendsto (fun ε : ℝ => ε * m) (𝓝[>] 0) (𝓝 (0 * m)) :=
          (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.mul_const _))
        rw [zero_mul] at this
        exact this.eventually (eventually_lt_nhds hs)
      · rw [Filter.eventually_all]
        intro j
        rw [Filter.eventually_all_finset]
        intro t' _
        by_cases h : t j < t'
        · have : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
            tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
          exact (this.eventually (eventually_lt_nhds (sub_pos.2 h))).mono
            fun ε hε _ => hε
        · exact Eventually.of_forall fun ε h' => absurd h' h
    obtain ⟨ε, hε0, hεm, hgap⟩ := hev.exists
    refine ⟨fun j => if o j then t j + ε else t j, ⟨fun j => ?_, ?_⟩, fun j => ?_⟩
    · dsimp only
      split_ifs
      · linarith [hTnn j _ (ht j)]
      · exact hTnn j _ (ht j)
    · have : ∀ j ∈ Finset.univ, (if o j then t j + ε else t j) ≤ t j + ε := by
        intro j _
        split_ifs <;> linarith
      calc ∑ j, (if o j then t j + ε else t j) ≤ ∑ j, (t j + ε) := Finset.sum_le_sum this
        _ = ∑ j, t j + ε * m := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_comm]
        _ ≤ c' := by linarith
    · unfold Makes
      dsimp only
      split_ifs with hj
      · refine ⟨fun hmem => ?_, by linarith, fun t' ht' hlt => ?_⟩
        · have := hgap j _ hmem (by linarith)
          linarith
        · by_contra hcon
          have := hgap j t' ht' (lt_of_not_ge hcon)
          linarith
      · rfl
  · refine ⟨t, ⟨fun j => hTnn j _ (ht j), haff.1⟩, fun j => ?_⟩
    have : o j = false := by simpa using fun h => hopen ⟨j, h⟩
    unfold Makes
    rw [if_neg (by simp [this])]

lemma blotto54_share {T : Finset ℝ} {t : ℝ} {o : Bool} {y y' x : ℝ}
    (hy : Makes T t o y) (hy' : Makes T t o y') (hx : x ∈ T) : share y x = share y' x := by
  unfold Makes at hy hy'
  split_ifs at hy hy'
  · have key : ∀ z, (z ∉ T ∧ t < z ∧ ∀ t' ∈ T, t' < z → t' ≤ t) → (x < z ↔ x ≤ t) ∧ z ≠ x :=
      fun z hz => ⟨⟨fun h => hz.2.2 x hx h, fun h => h.trans_lt hz.2.1⟩,
        fun h => hz.1 (h ▸ hx)⟩
    obtain ⟨h1, h2⟩ := key y hy
    obtain ⟨h1', h2'⟩ := key y' hy'
    unfold share
    by_cases hxt : x ≤ t
    · rw [if_pos (h1.2 hxt), if_pos (h1'.2 hxt)]
    · rw [if_neg (fun h => hxt (h1.1 h)), if_neg (fun h => hxt (h1'.1 h)), if_neg h2,
        if_neg h2']
  · rw [hy, hy']

theorem blotto54_main {m : ℕ} (T : Fin m → Finset ℝ) (hT0 : ∀ j, (0 : ℝ) ∈ T j)
    (hTnn : ∀ j, ∀ t ∈ T j, 0 ≤ t) (c' : ℝ) (hc' : 0 < c') :
    (∀ (t : Fin m → ℝ) (o : Fin m → Bool), (∀ j, t j ∈ T j) →
      ((∃ y ∈ X m c', ∀ j, Makes (T j) (t j) (o j) (y j)) ↔ Affordable t o c')) ∧
    (∀ (w : Fin m → ℝ) (P : Measure (Fin m → ℝ)), IsProbabilityMeasure P →
      P {x | ∀ j, x j ∈ T j}ᶜ = 0 →
      ∀ dev : (Fin m → ℝ) → (Fin m → Bool) → (Fin m → ℝ),
        (∀ t o, (∀ j, t j ∈ T j) → Affordable t o c' →
          dev t o ∈ X m c' ∧ ∀ j, Makes (T j) (t j) (o j) (dev t o j)) →
        IsGreatest
          {u : ℝ | ∃ (t : Fin m → ℝ) (o : Fin m → Bool), (∀ j, t j ∈ T j) ∧
            Affordable t o c' ∧ u = ∫ x, payoff w (dev t o) x ∂P}
          (U w P c')) := by
  refine ⟨fun t o ht => ⟨fun ⟨y, hy, hmk⟩ => blotto54_forward T c' t o y hy hmk,
    blotto54_backward T hTnn c' t o ht⟩, ?_⟩
  intro w P _ hP dev hdev
  set S := {u : ℝ | ∃ (t : Fin m → ℝ) (o : Fin m → Bool), (∀ j, t j ∈ T j) ∧
            Affordable t o c' ∧ u = ∫ x, payoff w (dev t o) x ∂P} with hS
  have hae : ∀ᵐ x ∂P, ∀ j, x j ∈ T j := mem_ae_iff.2 hP
  -- every feasible z gives the same expected payoff as the deviation for its choices
  have hrange : Set.range (fun z : X m c' => ∫ x, payoff w z.1 x ∂P) = S := by
    ext u
    constructor
    · rintro ⟨⟨z, hz⟩, rfl⟩
      have hne : ∀ j, ((T j).filter (· ≤ z j)).Nonempty := fun j =>
        ⟨0, Finset.mem_filter.2 ⟨hT0 j, hz.1 j⟩⟩
      let t : Fin m → ℝ := fun j => ((T j).filter (· ≤ z j)).max' (hne j)
      let o : Fin m → Bool := fun j => decide (z j ∉ T j)
      have htmem : ∀ j, t j ∈ (T j).filter (· ≤ z j) := fun j => Finset.max'_mem _ _
      have ht : ∀ j, t j ∈ T j := fun j => (Finset.mem_filter.1 (htmem j)).1
      have hmk : ∀ j, Makes (T j) (t j) (o j) (z j) := by
        intro j
        unfold Makes
        by_cases hzj : z j ∈ T j
        · rw [if_neg (by simp [o, hzj])]
          exact le_antisymm (Finset.le_max' ((T j).filter (· ≤ z j)) _
            (Finset.mem_filter.2 ⟨hzj, le_rfl⟩))
            (Finset.mem_filter.1 (htmem j)).2
        · rw [if_pos (by simp [o, hzj])]
          refine ⟨hzj, lt_of_le_of_ne (Finset.mem_filter.1 (htmem j)).2
            (fun h => hzj (h ▸ ht j)), fun t' ht' hlt => ?_⟩
          exact Finset.le_max' _ _ (Finset.mem_filter.2 ⟨ht', hlt.le⟩)
      have haff := blotto54_forward T c' t o z hz hmk
      refine ⟨t, o, ht, haff, ?_⟩
      apply integral_congr_ae
      filter_upwards [hae] with x hx
      unfold payoff
      exact Finset.sum_congr rfl fun j _ =>
        congrArg _ (blotto54_share (hmk j) ((hdev t o ht haff).2 j) (hx j))
    · rintro ⟨t, o, ht, haff, rfl⟩
      exact ⟨⟨dev t o, (hdev t o ht haff).1⟩, rfl⟩
  have hfin : S.Finite := by
    have hF : ((Set.univ : Set (Fin m)).pi (fun j => ((T j : Set ℝ))) ×ˢ
        (Set.univ : Set (Fin m → Bool))).Finite :=
      (Set.Finite.pi (fun j => (T j).finite_toSet)).prod Set.finite_univ
    refine (hF.image (fun p => ∫ x, payoff w (dev p.1 p.2) x ∂P)).subset ?_
    rintro u ⟨t, o, ht, _, rfl⟩
    exact ⟨(t, o), ⟨fun j _ => ht j, Set.mem_univ _⟩, rfl⟩
  have hne : S.Nonempty := by
    rw [← hrange]
    exact Set.range_nonempty_iff_nonempty.2
      ⟨⟨0, fun _ => le_rfl, by simpa using hc'.le⟩⟩
  have hU : U w P c' = sSup S := by
    unfold U
    rw [iSup, hrange]
  rw [hU]
  exact ⟨hne.csSup_mem hfin, fun u hu => le_csSup hfin.bddAbove hu⟩

theorem solution {m : ℕ} (T : Fin m → Finset ℝ) (hT0 : ∀ j, (0 : ℝ) ∈ T j)
    (hTnn : ∀ j, ∀ t ∈ T j, 0 ≤ t) (c' : ℝ) (hc' : 0 < c') :
    (∀ (t : Fin m → ℝ) (o : Fin m → Bool), (∀ j, t j ∈ T j) →
      ((∃ y ∈ X m c', ∀ j, Makes (T j) (t j) (o j) (y j)) ↔ Affordable t o c')) ∧
    (∀ (w : Fin m → ℝ) (P : Measure (Fin m → ℝ)), IsProbabilityMeasure P →
      P {x | ∀ j, x j ∈ T j}ᶜ = 0 →
      ∀ dev : (Fin m → ℝ) → (Fin m → Bool) → (Fin m → ℝ),
        (∀ t o, (∀ j, t j ∈ T j) → Affordable t o c' →
          dev t o ∈ X m c' ∧ ∀ j, Makes (T j) (t j) (o j) (dev t o j)) →
        IsGreatest
          {u : ℝ | ∃ (t : Fin m → ℝ) (o : Fin m → Bool), (∀ j, t j ∈ T j) ∧
            Affordable t o c' ∧ u = ∫ x, payoff w (dev t o) x ∂P}
          (U w P c')) :=
  blotto54_main T hT0 hTnn c' hc'
