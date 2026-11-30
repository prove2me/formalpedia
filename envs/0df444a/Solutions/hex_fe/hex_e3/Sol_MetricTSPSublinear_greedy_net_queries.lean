-- Prove2me | solution 1 for MetricTSPSublinear.greedy_net_queries
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:53:27.4422+00:00
-- url     : https://prove2.me/submissions/78e2be17-12a0-4d7d-8501-8d67e2bc7087

import Mathlib
import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight
import Theorems.hex_a1.hex_36.Thm_MetricTSPSublinear_net_size_bound

open MetricTSPSublinear

theorem solution {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d) (r : ℝ) (hr : 0 < r) :
    let res := (List.finRange n).foldl (fun (p : Finset (Fin n) × ℕ) v =>
      (if ∀ u ∈ p.1, r < d v u then insert v p.1 else p.1, p.2 + p.1.card)) (∅, 0)
    (∀ v, ∃ u ∈ res.1, d v u ≤ r) ∧ (∀ u ∈ res.1, ∀ w ∈ res.1, u ≠ w → r < d u w) ∧
    (res.1.card : ℝ) ≤ max 1 (2 * DoublingMST.mstWeight d / r) ∧
    (res.2 : ℝ) ≤ n * max 1 (2 * DoublingMST.mstWeight d / r) := by
  obtain ⟨h0, hs, ht⟩ := hd
  have hsymm : ∀ u v, d u v = d v u := hs
  have hzero : ∀ v, d v v = 0 := fun v => (h0 v v).2 rfl
  have hg : let res := (List.finRange n).foldl (fun (p : Finset (Fin n) × ℕ) v =>
      (if ∀ u ∈ p.1, r < d v u then insert v p.1 else p.1, p.2 + p.1.card)) (∅, 0)
    res.1 ⊆ (List.finRange n).toFinset ∧
    (∀ v ∈ (List.finRange n), ∃ u ∈ res.1, d v u ≤ r) ∧
    (∀ u ∈ res.1, ∀ w ∈ res.1, u ≠ w → r < d u w) ∧
    res.2 ≤ (List.finRange n).length * res.1.card := by
    have hr0 : 0 ≤ r := hr.le
    generalize List.finRange n = L
    intro res
    set step := fun (p : Finset (Fin n) × ℕ) (v : Fin n) =>
      ((if ∀ u ∈ p.1, r < d v u then insert v p.1 else p.1), p.2 + p.1.card) with hstep
    have key : ∀ (L : List (Fin n)) (N0 : Finset (Fin n)) (c0 : ℕ),
        (∀ u ∈ N0, ∀ w ∈ N0, u ≠ w → r < d u w) →
        let q := L.foldl step (N0, c0)
        N0 ⊆ q.1 ∧ q.1 ⊆ N0 ∪ L.toFinset ∧ (∀ v ∈ L, ∃ u ∈ q.1, d v u ≤ r) ∧
          (∀ u ∈ q.1, ∀ w ∈ q.1, u ≠ w → r < d u w) ∧ q.2 ≤ c0 + L.length * q.1.card := by
      intro L
      induction L with
      | nil => intro N0 c0 hsep; simp only [List.foldl_nil]; refine ⟨le_rfl, by simp, by simp, hsep, by simp⟩
      | cons v L ih =>
        intro N0 c0 hsep
        simp only [List.foldl_cons]
        set N1 := (if ∀ u ∈ N0, r < d v u then insert v N0 else N0) with hN1
        have hstep1 : step (N0, c0) v = (N1, c0 + N0.card) := rfl
        rw [hstep1]
        have hsep1 : ∀ u ∈ N1, ∀ w ∈ N1, u ≠ w → r < d u w := by
          rw [hN1]
          split_ifs with hc
          · intro u hu w hw huw
            rw [Finset.mem_insert] at hu hw
            rcases hu with rfl | hu <;> rcases hw with rfl | hw
            · exact absurd rfl huw
            · exact hc w hw
            · rw [hsymm]; exact hc u hu
            · exact hsep u hu w hw huw
          · exact hsep
        obtain ⟨h1, h2, h3, h4, h5⟩ := ih N1 (c0 + N0.card) hsep1
        have hN01 : N0 ⊆ N1 := by
          rw [hN1]; split_ifs
          · exact Finset.subset_insert _ _
          · exact le_rfl
        refine ⟨hN01.trans h1, ?_, ?_, h4, ?_⟩
        · intro x hx
          have := h2 hx
          rw [Finset.mem_union] at this ⊢
          rcases this with h | h
          · rw [hN1] at h
            split_ifs at h
            · rw [Finset.mem_insert] at h
              rcases h with rfl | h
              · right; simp
              · left; exact h
            · left; exact h
          · right; simp [List.mem_toFinset.mp h]
        · intro x hx
          rw [List.mem_cons] at hx
          rcases hx with rfl | hx
          · by_cases hc : ∀ u ∈ N0, r < d x u
            · refine ⟨x, h1 ?_, by rw [hzero]; exact hr0⟩
              rw [hN1, if_pos hc]; exact Finset.mem_insert_self _ _
            · push Not at hc
              obtain ⟨u, hu, hdu⟩ := hc
              exact ⟨u, h1 (hN01 hu), hdu⟩
          · exact h3 x hx
        · have hc := Finset.card_le_card (hN01.trans h1)
          simp only [List.length_cons]
          nlinarith
    obtain ⟨-, h2, h3, h4, h5⟩ := key L ∅ 0 (by simp)
    refine ⟨fun x hx => by simpa using h2 hx, h3, h4, by simpa using h5⟩
  intro res
  obtain ⟨-, hcov, hsep, hcnt⟩ := hg
  have hcard : (res.1.card : ℝ) ≤ max 1 (2 * DoublingMST.mstWeight d / r) := by
    by_cases h2 : 2 ≤ res.1.card
    · have := net_size_bound d ⟨h0, hs, ht⟩ res.1 r hr.le h2 (fun a ha b hb hab => (hsep a ha b hb hab).le)
      refine le_max_of_le_right ?_
      rw [le_div_iff₀ hr]; linarith
    · refine le_max_of_le_left ?_
      have : res.1.card ≤ 1 := by omega
      exact_mod_cast this
  refine ⟨fun v => hcov v (List.mem_finRange v), hsep, hcard, ?_⟩
  rw [List.length_finRange] at hcnt
  calc (res.2 : ℝ) ≤ (n : ℝ) * res.1.card := by exact_mod_cast hcnt
    _ ≤ n * max 1 (2 * DoublingMST.mstWeight d / r) :=
        mul_le_mul_of_nonneg_left hcard (Nat.cast_nonneg _)
