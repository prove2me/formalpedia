-- Prove2me | solution 1 for FoundationsML.MultiClass.one_vs_all_hinge_isc_dominant_class
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:53:16.724304+00:00
-- url     : https://prove2.me/submissions/4ca975c2-b4fc-4fcc-afb2-94dab4bc2e29

import Mathlib

open Finset

namespace ZHGAux

/-- hinge one-vs-all binary risk -/
noncomputable def h (r s : ℝ) : ℝ := r * max (1 - s) 0 + (1 - r) * max (1 + s) 0

lemma h_mono_left {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) {s s' : ℝ} (hs : -1 ≤ s) (hss : s ≤ s') :
    h r s ≤ h r s' := by
  unfold h
  rw [max_eq_left (by linarith : (0:ℝ) ≤ 1 + s), max_eq_left (by linarith : (0:ℝ) ≤ 1 + s')]
  rcases le_total s 1 with h1 | h1 <;> rcases le_total s' 1 with h2 | h2
  · rw [max_eq_left (show (0:ℝ) ≤ 1 - s by linarith), max_eq_left (show (0:ℝ) ≤ 1 - s' by linarith)]
    nlinarith
  · rw [max_eq_left (show (0:ℝ) ≤ 1 - s by linarith), max_eq_right (show 1 - s' ≤ 0 by linarith)]
    nlinarith
  · rw [show s' = s by linarith]
  · rw [max_eq_right (show 1 - s ≤ 0 by linarith), max_eq_right (show 1 - s' ≤ 0 by linarith)]
    nlinarith

lemma h_mono_right {r : ℝ} (hr : 1 / 2 ≤ r) (_hr1 : r ≤ 1) {s s' : ℝ} (hs' : s' ≤ 1) (hss : s ≤ s') :
    h r s' ≤ h r s := by
  unfold h
  rw [max_eq_left (by linarith : (0:ℝ) ≤ 1 - s), max_eq_left (by linarith : (0:ℝ) ≤ 1 - s')]
  rcases le_total (-1) s with h1 | h1 <;> rcases le_total (-1) s' with h2 | h2
  · rw [max_eq_left (show (0:ℝ) ≤ 1 + s by linarith), max_eq_left (show (0:ℝ) ≤ 1 + s' by linarith)]
    nlinarith
  · rw [show s' = s by linarith]
  · rw [max_eq_right (show 1 + s ≤ 0 by linarith), max_eq_left (show (0:ℝ) ≤ 1 + s' by linarith)]
    nlinarith
  · rw [max_eq_right (show 1 + s ≤ 0 by linarith), max_eq_right (show 1 + s' ≤ 0 by linarith)]
    nlinarith

lemma h_diag {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) (t : ℝ) :
    2 * (a + b) ≤ h a t + h b t := by
  unfold h
  rcases le_total t (-1) with h1 | h1
  · rw [max_eq_left (by linarith : (0:ℝ) ≤ 1 - t), max_eq_right (by linarith : 1 + t ≤ 0)]
    nlinarith
  rcases le_total t 1 with h2 | h2
  · rw [max_eq_left (by linarith : (0:ℝ) ≤ 1 - t), max_eq_left (by linarith : (0:ℝ) ≤ 1 + t)]
    nlinarith
  · rw [max_eq_right (by linarith : 1 - t ≤ 0), max_eq_left (by linarith : (0:ℝ) ≤ 1 + t)]
    nlinarith

lemma h_low {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (t : ℝ) : 2 * r ≤ h r t := by
  have := h_diag hr0 hr0 (by linarith) t
  linarith

lemma pair {a b fa fb : ℝ} (ha : 0 ≤ a) (hb : 1 / 2 < b) (hab : a + b ≤ 1) (hb1 : b ≤ 1)
    (hf : fb ≤ fa) : 2 * (a + b) ≤ h a fa + h b fb := by
  have ha2 : a ≤ 1 / 2 := by linarith
  -- choose the comparison point t
  rcases le_total fa 0 with h0 | h0
  · have h1 := h_mono_right hb.le hb1 (by linarith : fa ≤ 1) hf
    have := h_diag ha (by linarith) hab fa
    linarith
  rcases le_total fb 0 with h0' | h0'
  · have h1 := h_mono_left ha ha2 (by norm_num : (-1:ℝ) ≤ 0) h0
    have h2 := h_mono_right hb.le hb1 (by norm_num : (0:ℝ) ≤ 1) h0'
    have := h_diag ha (by linarith) hab 0
    linarith
  · have h1 := h_mono_left ha ha2 (by linarith : -1 ≤ fb) hf
    have := h_diag ha (by linarith) hab fb
    linarith

end ZHGAux

open ZHGAux

theorem solution :
    (∀ (K : ℕ) (q : Fin K → ℝ), (∀ c, 0 ≤ q c) → ∑ c, q c = 1 →
      ∀ i j : Fin K, 1 / 2 < q j → q i < q j →
      ∀ f : Fin K → ℝ, (∀ k, f k ≤ f i) → ∃ g : Fin K → ℝ,
        ∑ c, (q c * max (1 - g c) 0 + (1 - q c) * max (1 + g c) 0) + (4 * q j - 2) ≤
          ∑ c, (q c * max (1 - f c) 0 + (1 - q c) * max (1 + f c) 0)) ∧
    (∃ q : Fin 3 → ℝ, (∀ c, 0 ≤ q c) ∧ ∑ c, q c = 1 ∧ q 1 < q 0 ∧
      ∃ f : Fin 3 → ℝ, (∀ k, f k ≤ f 1) ∧ ∀ g : Fin 3 → ℝ,
        ∑ c, (q c * max (1 - f c) 0 + (1 - q c) * max (1 + f c) 0) ≤
          ∑ c, (q c * max (1 - g c) 0 + (1 - q c) * max (1 + g c) 0)) := by
  refine ⟨fun K q hq0 hq1 i j hj hij f hf => ?_, ?_⟩
  · have hijne : i ≠ j := fun h => by rw [h] at hij; exact lt_irrefl _ hij
    have hpair : q i + q j ≤ 1 := by
      rw [← hq1, ← Finset.sum_pair hijne]
      exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ => hq0 k
    have hj1 : q j ≤ 1 := by linarith [hq0 i]
    set g : Fin K → ℝ := fun c => if c = i then -1 else if c = j then 1 else f c with hg
    refine ⟨g, ?_⟩
    have hw : ∀ (u : Fin K → ℝ), ∑ c, (q c * max (1 - u c) 0 + (1 - q c) * max (1 + u c) 0) =
        h (q i) (u i) + h (q j) (u j) + ∑ c ∈ (univ.erase i).erase j, h (q c) (u c) := by
      intro u
      show ∑ c, h (q c) (u c) = _
      rw [← Finset.add_sum_erase _ _ (mem_univ i),
        ← Finset.add_sum_erase _ _ (mem_erase.2 ⟨hijne.symm, mem_univ j⟩)]
      ring
    rw [hw g, hw f]
    have hgi : g i = -1 := by simp [hg]
    have hgj : g j = 1 := by simp [hg, hijne.symm]
    have hrest : ∑ c ∈ (univ.erase i).erase j, h (q c) (g c) =
        ∑ c ∈ (univ.erase i).erase j, h (q c) (f c) := by
      refine Finset.sum_congr rfl fun c hc => ?_
      have hcj : c ≠ j := (mem_erase.1 hc).1
      have hci : c ≠ i := (mem_erase.1 (mem_erase.1 hc).2).1
      simp [hg, hci, hcj]
    rw [hgi, hgj, hrest]
    have hvi : h (q i) (-1) = 2 * q i := by unfold h; norm_num; ring
    have hvj : h (q j) 1 = 2 * (1 - q j) := by unfold h; norm_num; ring
    have := pair (hq0 i) hj hpair hj1 (hf j)
    linarith
  · refine ⟨![2 / 5, 3 / 10, 3 / 10], ?_, ?_, ?_, ![-1, -1, -1], ?_, ?_⟩
    · intro c; fin_cases c <;> norm_num
    · simp [Fin.sum_univ_three]; norm_num
    · norm_num
    · intro k; fin_cases k <;> simp
    · intro g
      show ∑ c, h (![2 / 5, 3 / 10, 3 / 10] c) (![-1, -1, -1] c) ≤
        ∑ c, h (![2 / 5, 3 / 10, 3 / 10] c) (g c)
      simp only [Fin.sum_univ_three]
      have h0 := h_low (r := 2 / 5) (by norm_num) (by norm_num) (g 0)
      have h1 := h_low (r := 3 / 10) (by norm_num) (by norm_num) (g 1)
      have h2 := h_low (r := 3 / 10) (by norm_num) (by norm_num) (g 2)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      have e1 : h (2 / 5) (-1) = 4 / 5 := by unfold h; norm_num
      have e2 : h (3 / 10) (-1) = 3 / 5 := by unfold h; norm_num
      rw [e1, e2]
      linarith
