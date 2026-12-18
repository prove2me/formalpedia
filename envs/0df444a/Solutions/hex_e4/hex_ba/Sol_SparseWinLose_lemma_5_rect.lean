-- Prove2me | solution 1 for SparseWinLose.lemma_5_rect
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T22:24:01.505809+00:00
-- url     : https://prove2.me/submissions/9b407f60-c0ad-4f85-a62e-69fc228ebb69

import Mathlib
import Definitions.hex_f3.hex_d3.Def_SparseWinLose_GameClasses
import Definitions.hex_6c.hex_05.Def_SparseWinLose_TypeOneSim

set_option autoImplicit false
namespace SparseWinLose.CntT
open scoped BigOperators

lemma cnt_le_card {N : ℕ} (v : Fin N → ℝ) (S : Set ℝ) (T : Finset (Fin N))
    (h : ∀ c, v c ∈ S → c ∈ T) : cnt v S ≤ T.card := by
  classical
  unfold cnt
  apply Finset.card_le_card
  intro c hc
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
  exact h c hc

lemma cnt_le_add {N M : ℕ} (v : Fin N → ℝ) (w : Fin M → ℝ) (S S' : Set ℝ) (T : Finset (Fin N))
    (f : Fin M → Fin N) (h : ∀ c, v c ∈ S → c ∈ T ∨ ∃ i, w i ∈ S' ∧ f i = c) :
    cnt v S ≤ T.card + cnt w S' := by
  classical
  unfold cnt
  calc (Finset.univ.filter (fun i => v i ∈ S)).card
      ≤ (T ∪ (Finset.univ.filter (fun i => w i ∈ S')).image f).card := by
        apply Finset.card_le_card
        intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
        rcases h c hc with h1 | ⟨i, hi, rfl⟩
        · exact Finset.mem_union_left _ h1
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, by simp [hi], rfl⟩)
    _ ≤ T.card + ((Finset.univ.filter (fun i => w i ∈ S')).image f).card := Finset.card_union_le _ _
    _ ≤ T.card + (Finset.univ.filter (fun i => w i ∈ S')).card := by
        gcongr; exact Finset.card_image_le

lemma cnt_le_map {N M : ℕ} (v : Fin N → ℝ) (w : Fin M → ℝ) (S S' : Set ℝ)
    (f : Fin N → Fin M) (hf : ∀ c, v c ∈ S → w (f c) ∈ S')
    (hinj : ∀ c c', v c ∈ S → v c' ∈ S → f c = f c' → c = c') : cnt v S ≤ cnt w S' := by
  classical
  unfold cnt
  rw [← Finset.card_image_of_injOn (f := f) (fun c hc c' hc' e => hinj c c'
    (by simpa using hc) (by simpa using hc') e)]
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  obtain ⟨c, hc, rfl⟩ := hx
  simpa using hf c hc

lemma cnt_eq_of_bij {N M : ℕ} (v : Fin N → ℝ) (w : Fin M → ℝ) (S S' : Set ℝ)
    (f : Fin M → Fin N) (hf : ∀ i, w i ∈ S' → v (f i) ∈ S)
    (hinj : ∀ i i', w i ∈ S' → w i' ∈ S' → f i = f i' → i = i')
    (hsurj : ∀ c, v c ∈ S → ∃ i, w i ∈ S' ∧ f i = c) : cnt v S = cnt w S' := by
  classical
  unfold cnt
  rw [← Finset.card_image_of_injOn (f := f) (fun c hc c' hc' e => hinj c c'
    (by simpa using hc) (by simpa using hc') e)]
  congr 1
  ext c
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hc; exact hsurj c hc
  · rintro ⟨i, hi, rfl⟩; exact hf i hi

lemma cnt_mono {N : ℕ} (v : Fin N → ℝ) {S S' : Set ℝ} (h : S ⊆ S') : cnt v S ≤ cnt v S' := by
  classical
  unfold cnt
  apply Finset.card_le_card
  intro c hc
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
  exact h hc

lemma exists_of_cnt_pos {N : ℕ} (v : Fin N → ℝ) (S : Set ℝ) (h : 0 < cnt v S) : ∃ i, v i ∈ S := by
  classical
  unfold cnt at h
  obtain ⟨i, hi⟩ := Finset.card_pos.mp h
  exact ⟨i, by simpa using hi⟩

lemma cnt_eq_zero {N : ℕ} (v : Fin N → ℝ) (S : Set ℝ) (h : ∀ i, v i ∉ S) : cnt v S = 0 := by
  classical
  unfold cnt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _; exact h i

lemma cnt_one_unique {N : ℕ} (v : Fin N → ℝ) (S : Set ℝ) (h : cnt v S = 1) :
    ∃ x, v x ∈ S ∧ ∀ c, v c ∈ S → c = x := by
  classical
  unfold cnt at h
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h
  refine ⟨x, ?_, fun c hc => ?_⟩
  · have : x ∈ Finset.univ.filter (fun i => v i ∈ S) := by rw [hx]; simp
    simpa using this
  · have : c ∈ Finset.univ.filter (fun i => v i ∈ S) := by simpa using hc
    rw [hx] at this; simpa using this

lemma cnt_one_of {N : ℕ} (v : Fin N → ℝ) (S : Set ℝ) (x : Fin N) (h : ∀ c, v c ∈ S ↔ c = x) :
    cnt v S = 1 := by
  classical
  unfold cnt
  rw [Finset.card_eq_one]
  refine ⟨x, ?_⟩
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact h c

end SparseWinLose.CntT

namespace SparseWinLose.L5R

open SparseWinLose SparseWinLose.CntT

variable {n m k : ℕ} {A : Fin n → Fin m → ℝ}

lemma enc0 (a : ℝ) : TypeOne.enc 8 a 0 = if a = 1 then 1 else 0 := by
  unfold TypeOne.enc
  by_cases h8 : a = 8
  · subst h8; norm_num
  · by_cases h2 : a = 2
    · subst h2; norm_num
    · simp [h8, h2]

lemma enc1 (a : ℝ) : TypeOne.enc 8 a 1 = if a = 8 then 4 else if a = 2 then 1 else 0 := by
  unfold TypeOne.enc
  by_cases h8 : a = 8
  · subst h8; norm_num
  · by_cases h2 : a = 2
    · subst h2; norm_num
    · simp [h8, h2]

lemma col_lt (hA : Re52Side A) (hk : TypeOne.KColsFirst 8 k A) (j : Fin m) (hj : j.val < k) :
    (∀ i, A i j ∈ ({0, 1, 2, 8} : Set ℝ)) ∧ cnt (fun i => A i j) {8} = 1 ∧
      cnt (fun i => A i j) {1, 2} ≤ 2 := by
  obtain ⟨i0, hi0⟩ := (hk.2 j).mp hj
  rcases hA.2.2.1 j with ⟨h01, _⟩ | ⟨h1, h2, h3⟩
  · have := h01 i0; simp only [hi0] at this; norm_num at this
  · exact ⟨h1, h2, h3⟩

lemma col_ge (hA : Re52Side A) (hk : TypeOne.KColsFirst 8 k A) (j : Fin m) (hj : k ≤ j.val) :
    (∀ i, A i j = 0 ∨ A i j = 1) ∧ cnt (fun i => A i j) {1} ≤ 2 := by
  rcases hA.2.2.1 j with ⟨h01, h1⟩ | ⟨_, h2, _⟩
  · exact ⟨h01, by omega⟩
  · obtain ⟨i, hi⟩ := exists_of_cnt_pos _ _ (by omega : 0 < cnt (fun i => A i j) {8})
    exact absurd ((hk.2 j).mpr ⟨i, hi⟩) (by omega)

lemma E2 (r : Fin (2 * k + n)) (c : Fin (3 * k + (m - k))) (hr : 2 * k ≤ r.val)
    (hc : c.val < 3 * k) (hkn : k ≤ m) :
    TypeOne.simA 8 k A r c = if c.val % 3 = 2 then 0 else
      TypeOne.enc 8 (A ⟨r.val - 2 * k, by have := r.isLt; omega⟩ ⟨c.val / 3, by omega⟩) (c.val % 3) := by
  simp only [TypeOne.simA, if_neg (show ¬ r.val < 2 * k by omega), if_pos hc, getE]
  rw [dif_pos ⟨by omega, by omega⟩]

lemma E3 (r : Fin (2 * k + n)) (c : Fin (3 * k + (m - k))) (hr : 2 * k ≤ r.val)
    (hc : 3 * k ≤ c.val) (hkn : k ≤ m) :
    TypeOne.simA 8 k A r c = A ⟨r.val - 2 * k, by have := r.isLt; omega⟩ ⟨k + (c.val - 3 * k), by omega⟩ := by
  simp only [TypeOne.simA, if_neg (show ¬ r.val < 2 * k by omega),
    if_neg (show ¬ c.val < 3 * k by omega), getE]
  rw [dif_pos ⟨by omega, by omega⟩]

lemma E1 (r : Fin (2 * k + n)) (c : Fin (3 * k + (m - k))) (hr : r.val < 2 * k) :
    TypeOne.simA 8 k A r c = if c.val < 3 * k ∧ c.val / 3 = r.val / 2 then
      (if c.val % 3 = 2 then 1 else TypeOne.S (r.val % 2) (c.val % 3)) else 0 := by
  simp only [TypeOne.simA, if_pos hr]


variable (hA : Re52Side A) (hk : TypeOne.KColsFirst 8 k A) (hn : 0 < n)
include hA hk hn

lemma colA (c : Fin (3 * k + (m - k))) (hc : 3 * k ≤ c.val) :
    Stage1Col (fun r => TypeOne.simA 8 k A r c) := by
  have hkn : k ≤ m := hk.1
  let j : Fin m := ⟨k + (c.val - 3 * k), by omega⟩
  obtain ⟨h01, hcnt⟩ := col_ge hA hk j (by simp [j])
  have hv : ∀ r : Fin (2 * k + n), TypeOne.simA 8 k A r c = 0 ∨
      (2 * k ≤ r.val ∧ TypeOne.simA 8 k A r c = A ⟨r.val - 2 * k, by have := r.isLt; omega⟩ j) := by
    intro r
    by_cases hr : r.val < 2 * k
    · left; rw [E1 r c hr, if_neg (by omega)]
    · right; exact ⟨by omega, E3 r c (by omega) hc hkn⟩
  left
  refine ⟨?_, ?_, ?_⟩
  · intro r
    rcases hv r with h | ⟨_, h⟩
    · simp [h]
    · rcases h01 ⟨r.val - 2 * k, by have := r.isLt; omega⟩ with h' | h' <;> simp [h, h']
  · refine le_trans (cnt_le_map _ (fun i => A i j) {1, 2} {1}
      (fun r => ⟨r.val - 2 * k, by have := r.isLt; omega⟩) ?_ ?_) (by omega)
    · intro r hr
      rcases hv r with h | ⟨_, h⟩
      · rw [h] at hr; norm_num at hr
      · rw [h] at hr
        rcases h01 ⟨r.val - 2 * k, by have := r.isLt; omega⟩ with h' | h'
        · rw [h'] at hr; norm_num at hr
        · simp only [Set.mem_singleton_iff]; exact h'
    · intro r r' hr hr' e
      rcases hv r with h | ⟨h1, _⟩
      · rw [h] at hr; norm_num at hr
      rcases hv r' with h | ⟨h1', _⟩
      · rw [h] at hr'; norm_num at hr'
      have := congrArg Fin.val e; simp at this
      exact Fin.ext (by omega)
  · refine le_trans (le_of_eq (cnt_eq_zero _ _ ?_)) (by omega)
    intro r hr
    rcases hv r with h | ⟨_, h⟩
    · rw [h] at hr; norm_num at hr
    · rw [h] at hr
      rcases h01 ⟨r.val - 2 * k, by have := r.isLt; omega⟩ with h' | h' <;> rw [h'] at hr <;> norm_num at hr

lemma colB (c : Fin (3 * k + (m - k))) (hc : c.val < 3 * k) (h2 : c.val % 3 = 2) :
    Stage1Col (fun r => TypeOne.simA 8 k A r c) := by
  have hkn : k ≤ m := hk.1
  have hv : ∀ r : Fin (2 * k + n), TypeOne.simA 8 k A r c = 0 ∨
      (r.val / 2 = c.val / 3 ∧ TypeOne.simA 8 k A r c = 1) := by
    intro r
    by_cases hr : r.val < 2 * k
    · rw [E1 r c hr]
      by_cases he : c.val / 3 = r.val / 2
      · right; exact ⟨he.symm, by rw [if_pos ⟨hc, he⟩, if_pos h2]⟩
      · left; rw [if_neg (by tauto)]
    · left; rw [E2 r c (by omega) hc hkn, if_pos h2]
  left
  refine ⟨?_, ?_, ?_⟩
  · intro r; rcases hv r with h | ⟨_, h⟩ <;> simp [h]
  · refine le_trans (cnt_le_card _ _ {⟨2 * (c.val / 3), by omega⟩, ⟨2 * (c.val / 3) + 1, by omega⟩} ?_)
      (le_trans Finset.card_le_two (by norm_num))
    intro r hr
    rcases hv r with h | ⟨he, _⟩
    · rw [h] at hr; norm_num at hr
    · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
  · refine le_trans (le_of_eq (cnt_eq_zero _ _ ?_)) (by omega)
    intro r hr
    rcases hv r with h | ⟨_, h⟩ <;> rw [h] at hr <;> norm_num at hr

lemma colC (c : Fin (3 * k + (m - k))) (hc : c.val < 3 * k) (h0 : c.val % 3 = 0) :
    Stage1Col (fun r => TypeOne.simA 8 k A r c) := by
  have hkn : k ≤ m := hk.1
  let j : Fin m := ⟨c.val / 3, by omega⟩
  obtain ⟨_, _, h12⟩ := col_lt hA hk j (by simp [j]; omega)
  have hv : ∀ r : Fin (2 * k + n), TypeOne.simA 8 k A r c = 0 ∨
      (r.val = 2 * (c.val / 3) ∧ TypeOne.simA 8 k A r c = 2) ∨
      (2 * k ≤ r.val ∧ A ⟨r.val - 2 * k, by have := r.isLt; omega⟩ j = 1 ∧ TypeOne.simA 8 k A r c = 1) := by
    intro r
    by_cases hr : r.val < 2 * k
    · rw [E1 r c hr]
      by_cases he : c.val / 3 = r.val / 2
      · rw [if_pos ⟨hc, he⟩, if_neg (by omega), h0]
        rcases Nat.mod_two_eq_zero_or_one r.val with hp | hp
        · right; left; exact ⟨by omega, by simp [TypeOne.S, hp]⟩
        · left; simp [TypeOne.S, hp]
      · left; rw [if_neg (by tauto)]
    · rw [E2 r c (by omega) hc hkn, if_neg (by omega), h0, enc0]
      by_cases ha : A ⟨r.val - 2 * k, by have := r.isLt; omega⟩ ⟨c.val / 3, by omega⟩ = 1
      · right; right; exact ⟨by omega, ha, by simp [ha]⟩
      · left; simp [ha]
  left
  refine ⟨?_, ?_, ?_⟩
  · intro r; rcases hv r with h | ⟨_, h⟩ | ⟨_, _, h⟩ <;> simp [h]
  · refine le_trans (cnt_le_add _ (fun i => A i j) {1, 2} {1, 2} {⟨2 * (c.val / 3), by omega⟩}
      (fun i => ⟨2 * k + i.val, by omega⟩) ?_) (by first | omega | (simp; done) | (simp; omega))
    intro r hr
    rcases hv r with h | ⟨he, _⟩ | ⟨h1, ha, _⟩
    · rw [h] at hr; norm_num at hr
    · left; simp [Fin.ext_iff, he]
    · right; exact ⟨⟨r.val - 2 * k, by have := r.isLt; omega⟩, by simp [ha], Fin.ext (by first | omega | (simp; done) | (simp; omega))⟩
  · refine le_trans (cnt_le_card _ _ {⟨2 * (c.val / 3), by omega⟩} ?_) (by simp)
    intro r hr
    rcases hv r with h | ⟨he, _⟩ | ⟨_, _, h⟩
    · rw [h] at hr; norm_num at hr
    · simp [Fin.ext_iff, he]
    · rw [h] at hr; norm_num at hr

lemma colD (c : Fin (3 * k + (m - k))) (hc : c.val < 3 * k) (h1 : c.val % 3 = 1) :
    Stage1Col (fun r => TypeOne.simA 8 k A r c) := by
  have hkn : k ≤ m := hk.1
  let j : Fin m := ⟨c.val / 3, by omega⟩
  obtain ⟨hvals, h8, h12⟩ := col_lt hA hk j (by simp [j]; omega)
  obtain ⟨i0, hi0, huniq⟩ := cnt_one_unique _ _ h8
  have hv : ∀ r : Fin (2 * k + n), TypeOne.simA 8 k A r c = 0 ∨
      (r.val = 2 * (c.val / 3) + 1 ∧ TypeOne.simA 8 k A r c = 1) ∨
      (2 * k ≤ r.val ∧ A ⟨r.val - 2 * k, by have := r.isLt; omega⟩ j = 2 ∧ TypeOne.simA 8 k A r c = 1) ∨
      (2 * k ≤ r.val ∧ A ⟨r.val - 2 * k, by have := r.isLt; omega⟩ j = 8 ∧ TypeOne.simA 8 k A r c = 4) := by
    intro r
    by_cases hr : r.val < 2 * k
    · rw [E1 r c hr]
      by_cases he : c.val / 3 = r.val / 2
      · rw [if_pos ⟨hc, he⟩, if_neg (by omega), h1]
        rcases Nat.mod_two_eq_zero_or_one r.val with hp | hp
        · left; simp [TypeOne.S, hp]
        · right; left; exact ⟨by omega, by simp [TypeOne.S, hp]⟩
      · left; rw [if_neg (by tauto)]
    · rw [E2 r c (by omega) hc hkn, if_neg (by omega), h1, enc1]
      by_cases ha8 : A ⟨r.val - 2 * k, by have := r.isLt; omega⟩ ⟨c.val / 3, by omega⟩ = 8
      · right; right; right; exact ⟨by omega, ha8, by simp [ha8]⟩
      · by_cases ha2 : A ⟨r.val - 2 * k, by have := r.isLt; omega⟩ ⟨c.val / 3, by omega⟩ = 2
        · right; right; left; exact ⟨by omega, ha2, by simp [ha2]⟩
        · left; simp [ha8, ha2]
  right
  refine ⟨?_, ?_, ?_⟩
  · intro r; rcases hv r with h | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> simp [h]
  · apply cnt_one_of _ _ ⟨2 * k + i0.val, by omega⟩
    intro r
    constructor
    · intro hr
      rcases hv r with h | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨h2k, ha, _⟩
      · rw [h] at hr; norm_num at hr
      · rw [h] at hr; norm_num at hr
      · rw [h] at hr; norm_num at hr
      · have := huniq ⟨r.val - 2 * k, by have := r.isLt; omega⟩ (by simp [ha])
        exact Fin.ext (by have := congrArg Fin.val this; simp at this ⊢; omega)
    · rintro rfl
      have e : (⟨2 * k + i0.val - 2 * k, by omega⟩ : Fin n) = i0 := Fin.ext (by simp)
      have hi0' : A i0 j = 8 := by simpa using hi0
      rw [E2 _ c (by simp) hc hkn, if_neg (by omega), h1, enc1]
      simp only [Set.mem_singleton_iff]
      have : A ⟨2 * k + i0.val - 2 * k, by omega⟩ ⟨c.val / 3, by omega⟩ = 8 := by rw [e]; exact hi0'
      rw [if_pos this]
  · refine le_trans (cnt_le_add _ (fun i => A i j) {1} {1, 2} {⟨2 * (c.val / 3) + 1, by omega⟩}
      (fun i => ⟨2 * k + i.val, by omega⟩) ?_) (by first | omega | (simp; done) | (simp; omega))
    intro r hr
    rcases hv r with h | ⟨he, _⟩ | ⟨h2k, ha, _⟩ | ⟨_, _, h⟩
    · rw [h] at hr; norm_num at hr
    · left; simp [Fin.ext_iff, he]
    · right; exact ⟨⟨r.val - 2 * k, by have := r.isLt; omega⟩, by simp [ha], Fin.ext (by first | omega | (simp; done) | (simp; omega))⟩
    · rw [h] at hr; norm_num at hr


omit hA in
lemma rowA (r : Fin (2 * k + n)) (hr : r.val < 2 * k) :
    Stage1Row (TypeOne.simA 8 k A r) := by
  have hkn : k ≤ m := hk.1
  have hv : ∀ c : Fin (3 * k + (m - k)), TypeOne.simA 8 k A r c = 0 ∨
      (c.val = 3 * (r.val / 2) + 2 ∧ TypeOne.simA 8 k A r c = 1) ∨
      (c.val = 3 * (r.val / 2) ∧ r.val % 2 = 0 ∧ TypeOne.simA 8 k A r c = 2) ∨
      (c.val = 3 * (r.val / 2) + 1 ∧ r.val % 2 = 1 ∧ TypeOne.simA 8 k A r c = 1) := by
    intro c
    rw [E1 r c hr]
    by_cases he : c.val < 3 * k ∧ c.val / 3 = r.val / 2
    · rw [if_pos he]
      by_cases h2 : c.val % 3 = 2
      · right; left; exact ⟨by omega, by rw [if_pos h2]⟩
      · rw [if_neg h2]
        rcases Nat.mod_two_eq_zero_or_one r.val with hp | hp
        · by_cases h0 : c.val % 3 = 0
          · right; right; left; exact ⟨by omega, hp, by simp [TypeOne.S, hp, h0]⟩
          · left; simp [TypeOne.S, hp, h0]
        · by_cases h0 : c.val % 3 = 0
          · left; simp [TypeOne.S, hp, h0]
          · right; right; right
            exact ⟨by omega, hp, by simp [TypeOne.S, hp, show c.val % 3 = 1 by omega]⟩
    · left; rw [if_neg he]
  rcases Nat.mod_two_eq_zero_or_one r.val with hp | hp
  · right; left
    refine ⟨?_, ?_, ?_⟩
    · intro c; rcases hv c with h | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> simp [h]
    · apply cnt_one_of _ _ ⟨3 * (r.val / 2), by omega⟩
      intro c
      constructor
      · intro hc
        rcases hv c with h | ⟨_, h⟩ | ⟨he, _, _⟩ | ⟨_, _, h⟩
        · rw [h] at hc; norm_num at hc
        · rw [h] at hc; norm_num at hc
        · exact Fin.ext he
        · rw [h] at hc; norm_num at hc
      · rintro rfl
        rcases hv ⟨3 * (r.val / 2), by omega⟩ with h | ⟨he, _⟩ | ⟨_, _, h⟩ | ⟨he, _, _⟩
        · rw [E1 _ _ hr, if_pos ⟨by first | omega | (simp; done) | (simp; omega), by first | omega | (simp; done) | (simp; omega)⟩] at h
          simp [TypeOne.S, hp] at h
        · simp at he
        · simp [h]
        · omega
    · refine le_trans (cnt_le_card _ _ {⟨3 * (r.val / 2) + 2, by omega⟩} ?_) (by simp)
      intro c hc
      rcases hv c with h | ⟨he, _⟩ | ⟨_, _, h⟩ | ⟨_, hp', _⟩
      · rw [h] at hc; norm_num at hc
      · simp [Fin.ext_iff, he]
      · rw [h] at hc; norm_num at hc
      · omega
  · left
    refine ⟨?_, ?_⟩
    · intro c
      rcases hv c with h | ⟨_, h⟩ | ⟨_, hp', _⟩ | ⟨_, _, h⟩
      · simp [h]
      · simp [h]
      · omega
      · simp [h]
    · refine le_trans (cnt_le_card _ _ {⟨3 * (r.val / 2) + 1, by omega⟩,
        ⟨3 * (r.val / 2) + 2, by omega⟩} ?_) (le_trans Finset.card_le_two (by norm_num))
      intro c hc
      rcases hv c with h | ⟨he, _⟩ | ⟨_, hp', _⟩ | ⟨he, _, _⟩
      · rw [h] at hc; norm_num at hc
      · simp [Fin.ext_iff, he]
      · omega
      · simp [Fin.ext_iff, he]

lemma rowB (r : Fin (2 * k + n)) (hr : 2 * k ≤ r.val) :
    Stage1Row (TypeOne.simA 8 k A r) := by
  have hkn : k ≤ m := hk.1
  let i : Fin n := ⟨r.val - 2 * k, by have := r.isLt; omega⟩
  have hv : ∀ c : Fin (3 * k + (m - k)), TypeOne.simA 8 k A r c = 0 ∨
      (c.val < 3 * k ∧ c.val % 3 = 0 ∧ A i ⟨c.val / 3, by omega⟩ = 1 ∧ TypeOne.simA 8 k A r c = 1) ∨
      (c.val < 3 * k ∧ c.val % 3 = 1 ∧ A i ⟨c.val / 3, by omega⟩ = 2 ∧ TypeOne.simA 8 k A r c = 1) ∨
      (c.val < 3 * k ∧ c.val % 3 = 1 ∧ A i ⟨c.val / 3, by omega⟩ = 8 ∧ TypeOne.simA 8 k A r c = 4) ∨
      ((∃ h : 3 * k ≤ c.val, A i ⟨k + (c.val - 3 * k), by omega⟩ = 1) ∧
        TypeOne.simA 8 k A r c = 1) := by
    intro c
    by_cases hc : c.val < 3 * k
    · rw [E2 r c hr hc hkn]
      by_cases h2 : c.val % 3 = 2
      · left; rw [if_pos h2]
      · rw [if_neg h2]
        by_cases h0 : c.val % 3 = 0
        · rw [h0, enc0]
          by_cases ha : A i ⟨c.val / 3, by omega⟩ = 1
          · right; left; exact ⟨hc, by omega, ha, by simp [i] at ha ⊢; simp [ha]⟩
          · left; simp [i] at ha ⊢; simp [ha]
        · rw [show c.val % 3 = 1 by omega, enc1]
          by_cases ha8 : A i ⟨c.val / 3, by omega⟩ = 8
          · right; right; right; left
            exact ⟨hc, by omega, ha8, by simp [i] at ha8 ⊢; simp [ha8]⟩
          · by_cases ha2 : A i ⟨c.val / 3, by omega⟩ = 2
            · right; right; left
              exact ⟨hc, by omega, ha2, by simp [i] at ha2 ⊢; simp [ha2]⟩
            · left; simp [i] at ha8 ha2 ⊢; simp [ha8, ha2]
    · rw [E3 r c hr (by omega) hkn]
      obtain ⟨h01, _⟩ := col_ge hA hk ⟨k + (c.val - 3 * k), by omega⟩ (by simp)
      rcases h01 i with h | h
      · left; exact h
      · right; right; right; right; exact ⟨⟨by omega, h⟩, h⟩
  have hk8 : ∀ j : Fin m, A i j = 8 → j.val < k := fun j h => (hk.2 j).mpr ⟨i, h⟩
  rcases hA.2.2.2 i with ⟨hval, hcnt⟩ | ⟨h08, h8⟩
  · left
    have no8 : ∀ j, A i j ≠ 8 := by
      intro j h; have := hval j; rw [h] at this; norm_num at this
    refine ⟨?_, ?_⟩
    · intro c
      rcases hv c with h | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h8, _⟩ | ⟨_, h⟩
      · simp [h]
      · simp [h]
      · simp [h]
      · exact absurd h8 (no8 _)
      · simp [h]
    · let g : Fin (3 * k + (m - k)) → Fin m := fun c =>
        if hc : c.val < 3 * k then ⟨c.val / 3, by omega⟩ else ⟨k + (c.val - 3 * k), by omega⟩
      refine le_trans (cnt_le_map _ (A i) {1} {1, 2} g ?_ ?_) hcnt
      · intro c hc
        rcases hv c with h | ⟨hc3, _, ha, _⟩ | ⟨hc3, _, ha, _⟩ | ⟨_, _, h8, _⟩ | ⟨⟨hc3, ha⟩, _⟩
        · rw [h] at hc; norm_num at hc
        · simp [g, hc3, ha]
        · simp [g, hc3, ha]
        · exact absurd h8 (no8 _)
        · simp [g, show ¬ c.val < 3 * k by omega, ha]
      · intro c c' hc hc' e
        have key : ∀ d : Fin (3 * k + (m - k)), TypeOne.simA 8 k A r d ∈ ({1} : Set ℝ) →
            (d.val < 3 * k ∧ d.val % 3 = 0 ∧ A i ⟨d.val / 3, by omega⟩ = 1) ∨
            (d.val < 3 * k ∧ d.val % 3 = 1 ∧ A i ⟨d.val / 3, by omega⟩ = 2) ∨
            (3 * k ≤ d.val) := by
          intro d hd
          rcases hv d with h | ⟨a1, a2, a3, _⟩ | ⟨a1, a2, a3, _⟩ | ⟨_, _, h8, _⟩ | ⟨⟨a1, _⟩, _⟩
          · rw [h] at hd; norm_num at hd
          · left; exact ⟨a1, a2, a3⟩
          · right; left; exact ⟨a1, a2, a3⟩
          · exact absurd h8 (no8 _)
          · right; right; exact a1
        have ev := congrArg Fin.val e
        rcases key c hc with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | a1 <;>
          rcases key c' hc' with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | b1
        all_goals simp only [g, dif_pos, dif_neg, a1, b1, not_lt.mpr, not_false_eq_true] at ev
        all_goals first
          | exact Fin.ext (by omega)
          | (exfalso; omega)
          | (exfalso
             have e2 : (⟨c.val / 3, by omega⟩ : Fin m) = ⟨c'.val / 3, by omega⟩ := Fin.ext ev
             rw [e2] at a3; rw [a3] at b3; norm_num at b3)
          | (exfalso
             have e2 : (⟨c.val / 3, by omega⟩ : Fin m) = ⟨c'.val / 3, by omega⟩ := Fin.ext ev
             rw [e2] at a3; rw [a3] at b3; norm_num at b3)
  · right; right
    refine ⟨?_, ?_⟩
    · intro c
      rcases hv c with h | ⟨_, _, ha, _⟩ | ⟨_, _, ha, _⟩ | ⟨_, _, _, h⟩ | ⟨⟨_, ha⟩, _⟩
      · left; exact h
      · rcases h08 ⟨_, _⟩ with h | h <;> rw [ha] at h <;> norm_num at h
      · rcases h08 ⟨_, _⟩ with h | h <;> rw [ha] at h <;> norm_num at h
      · right; exact h
      · rcases h08 ⟨_, _⟩ with h | h <;> rw [ha] at h <;> norm_num at h
    · rw [← h8]
      let f : Fin m → Fin (3 * k + (m - k)) := fun j =>
        if hj : j.val < k then ⟨3 * j.val + 1, by omega⟩ else ⟨3 * k + (j.val - k), by omega⟩
      apply cnt_eq_of_bij _ (A i) {4} {8} f
      · intro j hj
        have hjk := hk8 j hj
        simp only [Set.mem_singleton_iff] at hj ⊢
        simp only [f, dif_pos hjk]
        rw [E2 r _ hr (by first | omega | (simp; done) | (simp; omega)) hkn, if_neg (by first | omega | (simp; done) | (simp; omega))]
        simp only [show (3 * j.val + 1) % 3 = 1 by omega, enc1]
        have e : (⟨(3 * j.val + 1) / 3, by omega⟩ : Fin m) = j := Fin.ext (by first | omega | (simp; done) | (simp; omega))
        have : A ⟨r.val - 2 * k, by have := r.isLt; omega⟩ ⟨(3 * j.val + 1) / 3, by omega⟩ = 8 := by
          rw [e]; exact hj
        rw [if_pos this]
      · intro j j' hj hj' e
        have := hk8 j hj; have := hk8 j' hj'
        simp only [f, dif_pos (hk8 j hj), dif_pos (hk8 j' hj')] at e
        exact Fin.ext (by have := congrArg Fin.val e; simp at this; omega)
      · intro c hc
        rcases hv c with h | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨hc3, h1, ha, _⟩ | ⟨_, h⟩
        · rw [h] at hc; norm_num at hc
        · rw [h] at hc; norm_num at hc
        · rw [h] at hc; norm_num at hc
        · refine ⟨⟨c.val / 3, by omega⟩, ha, ?_⟩
          simp only [f, dif_pos (show c.val / 3 < k by omega)]
          exact Fin.ext (by first | omega | (simp; done) | (simp; omega))
        · rw [h] at hc; norm_num at hc

end SparseWinLose.L5R

open SparseWinLose in
theorem solution (n m k : ℕ) (A : Fin n → Fin m → ℝ) (hA : Re52Side A)
    (hk : TypeOne.KColsFirst 8 k A) :
    Stage1Side (TypeOne.simA 8 k A) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hk0 : k = 0 := by
      by_contra h
      exact (((hk.2 ⟨0, by have := hk.1; omega⟩).1 (by simp; omega)).elim fun i _ => i.elim0)
    subst hk0
    refine ⟨fun c => Or.inl ⟨fun i => i.elim0, ?_, ?_⟩, fun r => r.elim0⟩
    · rw [SparseWinLose.CntT.cnt_eq_zero _ _ (fun i => i.elim0)]; omega
    · rw [SparseWinLose.CntT.cnt_eq_zero _ _ (fun i => i.elim0)]; omega
  refine ⟨fun c => ?_, fun r => ?_⟩
  · by_cases hc : c.val < 3 * k
    · have : c.val % 3 = 0 ∨ c.val % 3 = 1 ∨ c.val % 3 = 2 := by omega
      rcases this with h | h | h
      · exact SparseWinLose.L5R.colC hA hk hn c hc h
      · exact SparseWinLose.L5R.colD hA hk hn c hc h
      · exact SparseWinLose.L5R.colB hA hk hn c hc h
    · exact SparseWinLose.L5R.colA hA hk hn c (by omega)
  · by_cases hr : r.val < 2 * k
    · exact SparseWinLose.L5R.rowA hk hn r hr
    · exact SparseWinLose.L5R.rowB hA hk hn r (by omega)
