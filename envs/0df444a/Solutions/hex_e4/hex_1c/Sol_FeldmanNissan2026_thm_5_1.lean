-- Prove2me | solution 1 for FeldmanNissan2026.thm_5_1
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:10:30.550853+00:00
-- url     : https://prove2.me/submissions/8a9c960f-0960-485e-8a90-ea335cd8389a

import Definitions.hex_b1.hex_bd.Def_FeldmanNissan2026_Defs
import Mathlib

open FeldmanNissan2026

namespace E12

def tbl : List (List ℕ) :=
  [[48548, 48001, 48000, 12084, 12001, 12000, 3116, 3001, 3000, 572, 532, 152, 88, 80, 8],
   [48532, 48001, 48000, 12004, 12001, 12000, 3004, 3001, 3000, 636, 560, 140, 60, 32, 8],
   [48536, 48001, 48000, 12080, 12001, 12000, 3112, 3001, 3000, 540, 532, 160, 52, 44, 8]]

def W' (i g : ℕ) : ℕ := (tbl.getD i []).getD g 0

theorem vId_eq (i : Fin 3) (g : Fin 15) : vIdentical i g = (W' i.val g.val : ℝ) := by
  fin_cases i <;> fin_cases g <;> simp [vIdentical, W', tbl]

theorem W'_pos : ∀ i < 3, ∀ g < 15, 0 < W' i g := by decide

def sumW (i : ℕ) (l : List ℕ) : ℕ := (l.map (W' i)).sum

def bl (Z : ℕ → ℕ) (j k : ℕ) : List ℕ := (List.range 15).filter (fun h => decide (h < k) && Z h == j)
def sufL (k : ℕ) : List ℕ := (List.range 15).filter (fun h => decide (k ≤ h))

def PrB (k : ℕ) (Z : ℕ → ℕ) : Bool :=
  (List.range 3).any fun i => (List.range 3).any fun j => i != j &&
    (List.range k).any fun g => Z g == j &&
      decide (sumW i (bl Z i k) + sumW i (sufL k) + W' i g < sumW i (bl Z j k))

def hitB (w : ℕ → ℕ) : List ℕ → ℕ → ℕ → ℕ → Bool
  | [], a, t, tot => decide (t < a ∧ a + t < tot)
  | g :: l, a, t, tot =>
    if t < a ∧ a + t < tot then true
    else if tot ≤ a + t then false
    else if a + (l.map w).sum + w g ≤ t then false
    else hitB w l (a + w g) t tot || hitB w l a t tot

def leafB (Z : ℕ → ℕ) : Bool :=
  (List.range 3).any fun i => (List.range 3).any fun j => i != j &&
    hitB (W' i) ((List.range 15).filter (fun h => Z h == i || Z h == j)) 0
      (sumW i (bl Z i 15)) (sumW i ((List.range 15).filter (fun h => Z h == i || Z h == j)))

def searchB : ℕ → ℕ → (ℕ → ℕ) → Bool
  | 0, _, Z => leafB Z
  | f+1, k, Z => PrB k Z ||
      [0, 1, 2].all fun a => searchB f (k+1) (fun h => if h = k then a else Z h)

def nvF (i : Fin 3) (S : Finset (Fin 15)) : ℕ := ∑ g ∈ S, W' i.val g.val

def ViolF (Y : Fin 15 → Fin 3) : Prop :=
  ∃ i j : Fin 3, i ≠ j ∧ ∃ A ⊆ bundle Y i ∪ bundle Y j,
    nvF i (bundle Y i) < nvF i A ∧ nvF i (bundle Y i) < nvF i ((bundle Y i ∪ bundle Y j) \ A)

theorem pmms_not_viol (Y : Fin 15 → Fin 3) (h : IsPMMS vIdentical 1 Y) : ¬ ViolF Y := by
  rintro ⟨i, j, hij, A, hA, h1, h2⟩
  have hp := h i j hij
  have hval : ∀ S : Finset (Fin 15), val (vIdentical i) S = (nvF i S : ℝ) := by
    intro S
    simp [val, nvF, vId_eq]
  have hle : min (val (vIdentical i) A) (val (vIdentical i) ((bundle Y i ∪ bundle Y j) \ A)) ≤
      mu2 (vIdentical i) (bundle Y i ∪ bundle Y j) := by
    unfold mu2
    exact Finset.le_sup' (fun A => min (val (vIdentical i) A)
      (val (vIdentical i) ((bundle Y i ∪ bundle Y j) \ A))) (Finset.mem_powerset.2 hA)
  rw [hval, hval] at hle
  rw [hval] at hp
  have h1' : (nvF i (bundle Y i) : ℝ) < nvF i A := by exact_mod_cast h1
  have h2' : (nvF i (bundle Y i) : ℝ) < nvF i ((bundle Y i ∪ bundle Y j) \ A) := by exact_mod_cast h2
  have := lt_min h1' h2'
  linarith

theorem bridge (p : ℕ → Bool) (f : ℕ → ℕ) :
    ∑ g ∈ Finset.univ.filter (fun g : Fin 15 => p g.val = true), f g.val =
      (((List.range 15).filter p).map f).sum := by
  rw [Finset.sum_filter]
  have h1 := Fin.sum_univ_eq_sum_range (fun x => if p x = true then f x else 0) 15
  rw [h1]
  have : ∀ n, ∑ x ∈ Finset.range n, (if p x = true then f x else 0) =
      (((List.range n).filter p).map f).sum := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, List.range_succ, List.filter_append, List.map_append,
        List.sum_append]
      by_cases hp : p n = true <;> simp [hp]
  exact this 15

theorem bridgeA (A : Finset ℕ) (hA : A ⊆ Finset.range 15) (f : ℕ → ℕ) :
    ∑ g ∈ Finset.univ.filter (fun g : Fin 15 => g.val ∈ A), f g.val = ∑ g ∈ A, f g := by
  rw [Finset.sum_filter]
  have h1 := Fin.sum_univ_eq_sum_range (fun x => if x ∈ A then f x else 0) 15
  rw [h1, Finset.sum_ite_mem]
  rw [Finset.inter_eq_right.2 hA]

theorem hit_sound (w : ℕ → ℕ) : ∀ (l : List ℕ) (a t tot : ℕ), l.Nodup → hitB w l a t tot = true →
    ∃ A : Finset ℕ, A ⊆ l.toFinset ∧ t < a + ∑ g ∈ A, w g ∧ a + ∑ g ∈ A, w g + t < tot := by
  intro l
  induction l with
  | nil =>
    intro a t tot _ h
    simp only [hitB, decide_eq_true_eq] at h
    exact ⟨∅, by simp, by simpa using h.1, by simpa using h.2⟩
  | cons g l ih =>
    intro a t tot hnd h
    have hnd' := List.nodup_cons.1 hnd
    unfold hitB at h
    by_cases c1 : t < a ∧ a + t < tot
    · rw [if_pos c1] at h
      exact ⟨∅, by simp, by simpa using c1.1, by simpa using c1.2⟩
    · rw [if_neg c1] at h
      by_cases c2 : tot ≤ a + t
      · rw [if_pos c2] at h; simp at h
      · rw [if_neg c2] at h
        by_cases c3 : a + (l.map w).sum + w g ≤ t
        · rw [if_pos c3] at h; simp at h
        · rw [if_neg c3] at h
          rcases Bool.or_eq_true_iff.1 h with h | h
          · obtain ⟨A, hA, h1, h2⟩ := ih (a + w g) t tot hnd'.2 h
            have hg : g ∉ A := fun hg => hnd'.1 (List.mem_toFinset.1 (hA hg))
            refine ⟨insert g A, ?_, ?_, ?_⟩
            · intro x hx
              rcases Finset.mem_insert.1 hx with rfl | hx
              · simp
              · simp [List.mem_toFinset.1 (hA hx)]
            · rw [Finset.sum_insert hg]; omega
            · rw [Finset.sum_insert hg]; omega
          · obtain ⟨A, hA, h1, h2⟩ := ih a t tot hnd'.2 h
            refine ⟨A, ?_, h1, h2⟩
            intro x hx
            simp [List.mem_toFinset.1 (hA hx)]

theorem sumW_eq (i : ℕ) (p : ℕ → Bool) :
    sumW i ((List.range 15).filter p) =
      ∑ g ∈ Finset.univ.filter (fun g : Fin 15 => p g.val = true), W' i g.val :=
  (bridge p (W' i)).symm

theorem prune_sound (k : ℕ) (hk : k ≤ 15) (Z : ℕ → ℕ) (Y : Fin 15 → Fin 3)
    (hag : ∀ g : Fin 15, g.val < k → (Y g).val = Z g.val) (h : PrB k Z = true) : ViolF Y := by
  simp only [PrB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq,
    List.mem_range, ne_eq] at h
  obtain ⟨i, hi, j, hj, hij, g, hg, hZg, hlt⟩ := h
  have hg15 : g < 15 := by omega
  have hpos := W'_pos i hi g hg15
  obtain ⟨iF, rfl⟩ : ∃ iF : Fin 3, iF.val = i := ⟨⟨i, hi⟩, rfl⟩
  obtain ⟨jF, rfl⟩ : ∃ jF : Fin 3, jF.val = j := ⟨⟨j, hj⟩, rfl⟩
  obtain ⟨gF, rfl⟩ : ∃ gF : Fin 15, gF.val = g := ⟨⟨g, hg15⟩, rfl⟩
  have hYg : Y gF = jF := Fin.ext (by rw [hag gF hg]; exact hZg)
  have hne : iF ≠ jF := fun e => hij (congrArg Fin.val e)
  -- (a)
  have ha : sumW iF.val (bl Z jF.val k) ≤ nvF iF (bundle Y jF) := by
    unfold bl
    rw [sumW_eq]
    apply Finset.sum_le_sum_of_subset
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at hx
    simp only [bundle, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Fin.ext (by rw [hag x hx.1]; exact hx.2)
  -- (b)
  have hb : nvF iF (bundle Y iF) ≤ sumW iF.val (bl Z iF.val k) + sumW iF.val (sufL k) := by
    unfold bl sufL
    rw [sumW_eq, sumW_eq]
    have hsub : bundle Y iF ⊆ Finset.univ.filter (fun g : Fin 15 => (decide (g.val < k) && Z g.val == iF.val) = true)
        ∪ Finset.univ.filter (fun g : Fin 15 => decide (k ≤ g.val) = true) := by
      intro x hx
      simp only [bundle, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
        decide_eq_true_eq, beq_iff_eq]
      by_cases hx' : x.val < k
      · left; refine ⟨hx', ?_⟩; rw [← hag x hx', hx]
      · right; omega
    have h1 := Finset.sum_le_sum_of_subset (f := fun g : Fin 15 => W' iF.val g.val) hsub
    have h2 := Finset.sum_union_inter (s₁ := Finset.univ.filter (fun g : Fin 15 => (decide (g.val < k) && Z g.val == iF.val) = true))
      (s₂ := Finset.univ.filter (fun g : Fin 15 => decide (k ≤ g.val) = true)) (f := fun g : Fin 15 => W' iF.val g.val)
    unfold nvF
    omega
  refine ⟨iF, jF, hne, (bundle Y jF).erase gF, ?_, ?_, ?_⟩
  · intro x hx
    exact Finset.mem_union_right _ (Finset.mem_of_mem_erase hx)
  · have hgm : gF ∈ bundle Y jF := by simp [bundle, hYg]
    have := Finset.sum_erase_add (bundle Y jF) (fun g : Fin 15 => W' iF.val g.val) hgm
    unfold nvF at *
    omega
  · have hgm : gF ∈ bundle Y jF := by simp [bundle, hYg]
    have hgi : gF ∉ bundle Y iF := by simp [bundle, hYg, hne.symm]
    have hsub : insert gF (bundle Y iF) ⊆ (bundle Y iF ∪ bundle Y jF) \ (bundle Y jF).erase gF := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · simp [hgm]
      · have hxj : x ∉ bundle Y jF := by
          simp only [bundle, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          rw [hx]; exact hne
        simp [hx, hxj]
    have h1 := Finset.sum_le_sum_of_subset (f := fun g : Fin 15 => W' iF.val g.val) hsub
    rw [Finset.sum_insert hgi] at h1
    unfold nvF
    omega

theorem leaf_sound (Z : ℕ → ℕ) (Y : Fin 15 → Fin 3) (hag : ∀ g : Fin 15, (Y g).val = Z g.val)
    (h : leafB Z = true) : ViolF Y := by
  simp only [leafB, List.any_eq_true, Bool.and_eq_true, bne_iff_ne, List.mem_range, ne_eq] at h
  obtain ⟨i, hi, j, hj, hij, hh⟩ := h
  obtain ⟨iF, rfl⟩ : ∃ iF : Fin 3, iF.val = i := ⟨⟨i, hi⟩, rfl⟩
  obtain ⟨jF, rfl⟩ : ∃ jF : Fin 3, jF.val = j := ⟨⟨j, hj⟩, rfl⟩
  have hne : iF ≠ jF := fun e => hij (congrArg Fin.val e)
  set S := (List.range 15).filter (fun h => Z h == iF.val || Z h == jF.val) with hS
  have hnd : S.Nodup := (List.nodup_range).filter _
  obtain ⟨A, hA, h1, h2⟩ := hit_sound (W' iF.val) S 0 _ _ hnd hh
  have hmemS : ∀ x, x ∈ S ↔ x < 15 ∧ (Z x = iF.val ∨ Z x = jF.val) := by
    intro x; simp [hS]
  have hAr : A ⊆ Finset.range 15 := by
    intro x hx; have := (hmemS x).1 (List.mem_toFinset.1 (hA hx)); simpa using this.1
  set A' : Finset (Fin 15) := Finset.univ.filter (fun g : Fin 15 => g.val ∈ A) with hA'
  have hAsum : nvF iF A' = ∑ g ∈ A, W' iF.val g := bridgeA A hAr (W' iF.val)
  have hbi : ∀ x : Fin 15, x ∈ bundle Y iF ↔ Z x.val = iF.val := by
    intro x; simp only [bundle, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro e; rw [← hag x, e]
    · intro e; exact Fin.ext (by rw [hag x]; exact e)
  have hbj : ∀ x : Fin 15, x ∈ bundle Y jF ↔ Z x.val = jF.val := by
    intro x; simp only [bundle, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro e; rw [← hag x, e]
    · intro e; exact Fin.ext (by rw [hag x]; exact e)
  have hUnion : bundle Y iF ∪ bundle Y jF =
      Finset.univ.filter (fun g : Fin 15 => (Z g.val == iF.val || Z g.val == jF.val) = true) := by
    ext x; simp [hbi, hbj]
  have hti : nvF iF (bundle Y iF) = sumW iF.val (bl Z iF.val 15) := by
    unfold bl; rw [sumW_eq]; unfold nvF
    apply Finset.sum_congr
    · ext x; simp [hbi]
    · intros; rfl
  have htot : nvF iF (bundle Y iF ∪ bundle Y jF) = sumW iF.val S := by
    rw [hS, sumW_eq]; unfold nvF; rw [hUnion]
  have hA'sub : A' ⊆ bundle Y iF ∪ bundle Y jF := by
    intro x hx
    simp only [hA', Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [hUnion]
    have := (hmemS x.val).1 (List.mem_toFinset.1 (hA hx))
    simp [this.2]
  have hsd := Finset.sum_sdiff hA'sub (f := fun g : Fin 15 => W' iF.val g.val)
  refine ⟨iF, jF, hne, A', hA'sub, ?_, ?_⟩
  · rw [hti, hAsum]; simpa using h1
  · unfold nvF at *
    rw [hti]
    omega

theorem search_sound : ∀ (f k : ℕ) (Z : ℕ → ℕ), k + f = 15 → searchB f k Z = true →
    ∀ Y : Fin 15 → Fin 3, (∀ g : Fin 15, g.val < k → (Y g).val = Z g.val) → ViolF Y := by
  intro f
  induction f with
  | zero =>
    intro k Z hk h Y hag
    simp only [searchB] at h
    exact leaf_sound Z Y (fun g => hag g (by omega)) h
  | succ f ih =>
    intro k Z hk h Y hag
    simp only [searchB, Bool.or_eq_true] at h
    rcases h with h | h
    · exact prune_sound k (by omega) Z Y hag h
    · simp only [List.all_eq_true] at h
      have hk15 : k < 15 := by omega
      have := h (Y ⟨k, hk15⟩).val (by
        have := (Y ⟨k, hk15⟩).isLt
        simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
      refine ih (k+1) _ (by omega) this Y ?_
      intro g hg
      by_cases e : g.val = k
      · simp only [e, if_true]; congr 2; exact Fin.ext e
      · simp only [e, if_false]; exact hag g (by omega)

def pref5 (a b c d e : ℕ) : ℕ → ℕ := fun h =>
  if h = 0 then a else if h = 1 then b else if h = 2 then c else if h = 3 then d
  else if h = 4 then e else 0

set_option maxRecDepth 1000000 in
theorem t00000 : searchB 10 5 (pref5 0 0 0 0 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t00001 : searchB 10 5 (pref5 0 0 0 0 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t00002 : searchB 10 5 (pref5 0 0 0 0 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t00010 : searchB 10 5 (pref5 0 0 0 1 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t00011 : searchB 10 5 (pref5 0 0 0 1 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t00012 : searchB 10 5 (pref5 0 0 0 1 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t00020 : searchB 10 5 (pref5 0 0 0 2 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t00021 : searchB 10 5 (pref5 0 0 0 2 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t00022 : searchB 10 5 (pref5 0 0 0 2 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t00100 : searchB 10 5 (pref5 0 0 1 0 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t00101 : searchB 10 5 (pref5 0 0 1 0 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t00102 : searchB 10 5 (pref5 0 0 1 0 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t00110 : searchB 10 5 (pref5 0 0 1 1 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t00111 : searchB 10 5 (pref5 0 0 1 1 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t00112 : searchB 10 5 (pref5 0 0 1 1 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t00120 : searchB 10 5 (pref5 0 0 1 2 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t00121 : searchB 10 5 (pref5 0 0 1 2 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t00122 : searchB 10 5 (pref5 0 0 1 2 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t00200 : searchB 10 5 (pref5 0 0 2 0 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t00201 : searchB 10 5 (pref5 0 0 2 0 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t00202 : searchB 10 5 (pref5 0 0 2 0 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t00210 : searchB 10 5 (pref5 0 0 2 1 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t00211 : searchB 10 5 (pref5 0 0 2 1 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t00212 : searchB 10 5 (pref5 0 0 2 1 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t00220 : searchB 10 5 (pref5 0 0 2 2 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t00221 : searchB 10 5 (pref5 0 0 2 2 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t00222 : searchB 10 5 (pref5 0 0 2 2 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t01000 : searchB 10 5 (pref5 0 1 0 0 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t01001 : searchB 10 5 (pref5 0 1 0 0 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t01002 : searchB 10 5 (pref5 0 1 0 0 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t01010 : searchB 10 5 (pref5 0 1 0 1 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t01011 : searchB 10 5 (pref5 0 1 0 1 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t01012 : searchB 10 5 (pref5 0 1 0 1 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t01020 : searchB 10 5 (pref5 0 1 0 2 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t01021 : searchB 10 5 (pref5 0 1 0 2 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t01022 : searchB 10 5 (pref5 0 1 0 2 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t01100 : searchB 10 5 (pref5 0 1 1 0 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t01101 : searchB 10 5 (pref5 0 1 1 0 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t01102 : searchB 10 5 (pref5 0 1 1 0 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t01110 : searchB 10 5 (pref5 0 1 1 1 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t01111 : searchB 10 5 (pref5 0 1 1 1 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t01112 : searchB 10 5 (pref5 0 1 1 1 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t01120 : searchB 10 5 (pref5 0 1 1 2 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t01121 : searchB 10 5 (pref5 0 1 1 2 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t01122 : searchB 10 5 (pref5 0 1 1 2 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t01200 : searchB 10 5 (pref5 0 1 2 0 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t01201 : searchB 10 5 (pref5 0 1 2 0 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t01202 : searchB 10 5 (pref5 0 1 2 0 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t01210 : searchB 10 5 (pref5 0 1 2 1 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t01211 : searchB 10 5 (pref5 0 1 2 1 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t01212 : searchB 10 5 (pref5 0 1 2 1 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t01220 : searchB 10 5 (pref5 0 1 2 2 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t01221 : searchB 10 5 (pref5 0 1 2 2 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t01222 : searchB 10 5 (pref5 0 1 2 2 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t02000 : searchB 10 5 (pref5 0 2 0 0 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t02001 : searchB 10 5 (pref5 0 2 0 0 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t02002 : searchB 10 5 (pref5 0 2 0 0 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t02010 : searchB 10 5 (pref5 0 2 0 1 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t02011 : searchB 10 5 (pref5 0 2 0 1 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t02012 : searchB 10 5 (pref5 0 2 0 1 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t02020 : searchB 10 5 (pref5 0 2 0 2 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t02021 : searchB 10 5 (pref5 0 2 0 2 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t02022 : searchB 10 5 (pref5 0 2 0 2 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t02100 : searchB 10 5 (pref5 0 2 1 0 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t02101 : searchB 10 5 (pref5 0 2 1 0 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t02102 : searchB 10 5 (pref5 0 2 1 0 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t02110 : searchB 10 5 (pref5 0 2 1 1 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t02111 : searchB 10 5 (pref5 0 2 1 1 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t02112 : searchB 10 5 (pref5 0 2 1 1 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t02120 : searchB 10 5 (pref5 0 2 1 2 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t02121 : searchB 10 5 (pref5 0 2 1 2 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t02122 : searchB 10 5 (pref5 0 2 1 2 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t02200 : searchB 10 5 (pref5 0 2 2 0 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t02201 : searchB 10 5 (pref5 0 2 2 0 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t02202 : searchB 10 5 (pref5 0 2 2 0 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t02210 : searchB 10 5 (pref5 0 2 2 1 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t02211 : searchB 10 5 (pref5 0 2 2 1 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t02212 : searchB 10 5 (pref5 0 2 2 1 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t02220 : searchB 10 5 (pref5 0 2 2 2 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t02221 : searchB 10 5 (pref5 0 2 2 2 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t02222 : searchB 10 5 (pref5 0 2 2 2 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t10000 : searchB 10 5 (pref5 1 0 0 0 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t10001 : searchB 10 5 (pref5 1 0 0 0 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t10002 : searchB 10 5 (pref5 1 0 0 0 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t10010 : searchB 10 5 (pref5 1 0 0 1 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t10011 : searchB 10 5 (pref5 1 0 0 1 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t10012 : searchB 10 5 (pref5 1 0 0 1 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t10020 : searchB 10 5 (pref5 1 0 0 2 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t10021 : searchB 10 5 (pref5 1 0 0 2 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t10022 : searchB 10 5 (pref5 1 0 0 2 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t10100 : searchB 10 5 (pref5 1 0 1 0 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t10101 : searchB 10 5 (pref5 1 0 1 0 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t10102 : searchB 10 5 (pref5 1 0 1 0 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t10110 : searchB 10 5 (pref5 1 0 1 1 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t10111 : searchB 10 5 (pref5 1 0 1 1 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t10112 : searchB 10 5 (pref5 1 0 1 1 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t10120 : searchB 10 5 (pref5 1 0 1 2 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t10121 : searchB 10 5 (pref5 1 0 1 2 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t10122 : searchB 10 5 (pref5 1 0 1 2 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t10200 : searchB 10 5 (pref5 1 0 2 0 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t10201 : searchB 10 5 (pref5 1 0 2 0 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t10202 : searchB 10 5 (pref5 1 0 2 0 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t10210 : searchB 10 5 (pref5 1 0 2 1 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t10211 : searchB 10 5 (pref5 1 0 2 1 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t10212 : searchB 10 5 (pref5 1 0 2 1 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t10220 : searchB 10 5 (pref5 1 0 2 2 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t10221 : searchB 10 5 (pref5 1 0 2 2 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t10222 : searchB 10 5 (pref5 1 0 2 2 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t11000 : searchB 10 5 (pref5 1 1 0 0 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t11001 : searchB 10 5 (pref5 1 1 0 0 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t11002 : searchB 10 5 (pref5 1 1 0 0 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t11010 : searchB 10 5 (pref5 1 1 0 1 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t11011 : searchB 10 5 (pref5 1 1 0 1 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t11012 : searchB 10 5 (pref5 1 1 0 1 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t11020 : searchB 10 5 (pref5 1 1 0 2 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t11021 : searchB 10 5 (pref5 1 1 0 2 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t11022 : searchB 10 5 (pref5 1 1 0 2 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t11100 : searchB 10 5 (pref5 1 1 1 0 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t11101 : searchB 10 5 (pref5 1 1 1 0 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t11102 : searchB 10 5 (pref5 1 1 1 0 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t11110 : searchB 10 5 (pref5 1 1 1 1 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t11111 : searchB 10 5 (pref5 1 1 1 1 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t11112 : searchB 10 5 (pref5 1 1 1 1 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t11120 : searchB 10 5 (pref5 1 1 1 2 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t11121 : searchB 10 5 (pref5 1 1 1 2 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t11122 : searchB 10 5 (pref5 1 1 1 2 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t11200 : searchB 10 5 (pref5 1 1 2 0 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t11201 : searchB 10 5 (pref5 1 1 2 0 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t11202 : searchB 10 5 (pref5 1 1 2 0 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t11210 : searchB 10 5 (pref5 1 1 2 1 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t11211 : searchB 10 5 (pref5 1 1 2 1 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t11212 : searchB 10 5 (pref5 1 1 2 1 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t11220 : searchB 10 5 (pref5 1 1 2 2 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t11221 : searchB 10 5 (pref5 1 1 2 2 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t11222 : searchB 10 5 (pref5 1 1 2 2 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t12000 : searchB 10 5 (pref5 1 2 0 0 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t12001 : searchB 10 5 (pref5 1 2 0 0 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t12002 : searchB 10 5 (pref5 1 2 0 0 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t12010 : searchB 10 5 (pref5 1 2 0 1 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t12011 : searchB 10 5 (pref5 1 2 0 1 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t12012 : searchB 10 5 (pref5 1 2 0 1 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t12020 : searchB 10 5 (pref5 1 2 0 2 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t12021 : searchB 10 5 (pref5 1 2 0 2 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t12022 : searchB 10 5 (pref5 1 2 0 2 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t12100 : searchB 10 5 (pref5 1 2 1 0 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t12101 : searchB 10 5 (pref5 1 2 1 0 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t12102 : searchB 10 5 (pref5 1 2 1 0 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t12110 : searchB 10 5 (pref5 1 2 1 1 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t12111 : searchB 10 5 (pref5 1 2 1 1 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t12112 : searchB 10 5 (pref5 1 2 1 1 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t12120 : searchB 10 5 (pref5 1 2 1 2 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t12121 : searchB 10 5 (pref5 1 2 1 2 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t12122 : searchB 10 5 (pref5 1 2 1 2 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t12200 : searchB 10 5 (pref5 1 2 2 0 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t12201 : searchB 10 5 (pref5 1 2 2 0 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t12202 : searchB 10 5 (pref5 1 2 2 0 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t12210 : searchB 10 5 (pref5 1 2 2 1 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t12211 : searchB 10 5 (pref5 1 2 2 1 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t12212 : searchB 10 5 (pref5 1 2 2 1 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t12220 : searchB 10 5 (pref5 1 2 2 2 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t12221 : searchB 10 5 (pref5 1 2 2 2 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t12222 : searchB 10 5 (pref5 1 2 2 2 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t20000 : searchB 10 5 (pref5 2 0 0 0 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t20001 : searchB 10 5 (pref5 2 0 0 0 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t20002 : searchB 10 5 (pref5 2 0 0 0 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t20010 : searchB 10 5 (pref5 2 0 0 1 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t20011 : searchB 10 5 (pref5 2 0 0 1 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t20012 : searchB 10 5 (pref5 2 0 0 1 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t20020 : searchB 10 5 (pref5 2 0 0 2 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t20021 : searchB 10 5 (pref5 2 0 0 2 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t20022 : searchB 10 5 (pref5 2 0 0 2 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t20100 : searchB 10 5 (pref5 2 0 1 0 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t20101 : searchB 10 5 (pref5 2 0 1 0 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t20102 : searchB 10 5 (pref5 2 0 1 0 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t20110 : searchB 10 5 (pref5 2 0 1 1 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t20111 : searchB 10 5 (pref5 2 0 1 1 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t20112 : searchB 10 5 (pref5 2 0 1 1 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t20120 : searchB 10 5 (pref5 2 0 1 2 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t20121 : searchB 10 5 (pref5 2 0 1 2 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t20122 : searchB 10 5 (pref5 2 0 1 2 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t20200 : searchB 10 5 (pref5 2 0 2 0 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t20201 : searchB 10 5 (pref5 2 0 2 0 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t20202 : searchB 10 5 (pref5 2 0 2 0 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t20210 : searchB 10 5 (pref5 2 0 2 1 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t20211 : searchB 10 5 (pref5 2 0 2 1 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t20212 : searchB 10 5 (pref5 2 0 2 1 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t20220 : searchB 10 5 (pref5 2 0 2 2 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t20221 : searchB 10 5 (pref5 2 0 2 2 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t20222 : searchB 10 5 (pref5 2 0 2 2 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t21000 : searchB 10 5 (pref5 2 1 0 0 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t21001 : searchB 10 5 (pref5 2 1 0 0 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t21002 : searchB 10 5 (pref5 2 1 0 0 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t21010 : searchB 10 5 (pref5 2 1 0 1 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t21011 : searchB 10 5 (pref5 2 1 0 1 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t21012 : searchB 10 5 (pref5 2 1 0 1 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t21020 : searchB 10 5 (pref5 2 1 0 2 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t21021 : searchB 10 5 (pref5 2 1 0 2 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t21022 : searchB 10 5 (pref5 2 1 0 2 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t21100 : searchB 10 5 (pref5 2 1 1 0 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t21101 : searchB 10 5 (pref5 2 1 1 0 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t21102 : searchB 10 5 (pref5 2 1 1 0 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t21110 : searchB 10 5 (pref5 2 1 1 1 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t21111 : searchB 10 5 (pref5 2 1 1 1 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t21112 : searchB 10 5 (pref5 2 1 1 1 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t21120 : searchB 10 5 (pref5 2 1 1 2 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t21121 : searchB 10 5 (pref5 2 1 1 2 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t21122 : searchB 10 5 (pref5 2 1 1 2 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t21200 : searchB 10 5 (pref5 2 1 2 0 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t21201 : searchB 10 5 (pref5 2 1 2 0 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t21202 : searchB 10 5 (pref5 2 1 2 0 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t21210 : searchB 10 5 (pref5 2 1 2 1 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t21211 : searchB 10 5 (pref5 2 1 2 1 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t21212 : searchB 10 5 (pref5 2 1 2 1 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t21220 : searchB 10 5 (pref5 2 1 2 2 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t21221 : searchB 10 5 (pref5 2 1 2 2 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t21222 : searchB 10 5 (pref5 2 1 2 2 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t22000 : searchB 10 5 (pref5 2 2 0 0 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t22001 : searchB 10 5 (pref5 2 2 0 0 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t22002 : searchB 10 5 (pref5 2 2 0 0 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t22010 : searchB 10 5 (pref5 2 2 0 1 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t22011 : searchB 10 5 (pref5 2 2 0 1 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t22012 : searchB 10 5 (pref5 2 2 0 1 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t22020 : searchB 10 5 (pref5 2 2 0 2 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t22021 : searchB 10 5 (pref5 2 2 0 2 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t22022 : searchB 10 5 (pref5 2 2 0 2 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t22100 : searchB 10 5 (pref5 2 2 1 0 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t22101 : searchB 10 5 (pref5 2 2 1 0 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t22102 : searchB 10 5 (pref5 2 2 1 0 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t22110 : searchB 10 5 (pref5 2 2 1 1 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t22111 : searchB 10 5 (pref5 2 2 1 1 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t22112 : searchB 10 5 (pref5 2 2 1 1 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t22120 : searchB 10 5 (pref5 2 2 1 2 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t22121 : searchB 10 5 (pref5 2 2 1 2 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t22122 : searchB 10 5 (pref5 2 2 1 2 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t22200 : searchB 10 5 (pref5 2 2 2 0 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t22201 : searchB 10 5 (pref5 2 2 2 0 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t22202 : searchB 10 5 (pref5 2 2 2 0 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t22210 : searchB 10 5 (pref5 2 2 2 1 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t22211 : searchB 10 5 (pref5 2 2 2 1 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t22212 : searchB 10 5 (pref5 2 2 2 1 2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t22220 : searchB 10 5 (pref5 2 2 2 2 0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t22221 : searchB 10 5 (pref5 2 2 2 2 1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem t22222 : searchB 10 5 (pref5 2 2 2 2 2) = true := by decide +kernel

theorem top (a b c d e : Fin 3) : searchB 10 5 (pref5 a.val b.val c.val d.val e.val) = true := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases e
  · exact t00000
  · exact t00001
  · exact t00002
  · exact t00010
  · exact t00011
  · exact t00012
  · exact t00020
  · exact t00021
  · exact t00022
  · exact t00100
  · exact t00101
  · exact t00102
  · exact t00110
  · exact t00111
  · exact t00112
  · exact t00120
  · exact t00121
  · exact t00122
  · exact t00200
  · exact t00201
  · exact t00202
  · exact t00210
  · exact t00211
  · exact t00212
  · exact t00220
  · exact t00221
  · exact t00222
  · exact t01000
  · exact t01001
  · exact t01002
  · exact t01010
  · exact t01011
  · exact t01012
  · exact t01020
  · exact t01021
  · exact t01022
  · exact t01100
  · exact t01101
  · exact t01102
  · exact t01110
  · exact t01111
  · exact t01112
  · exact t01120
  · exact t01121
  · exact t01122
  · exact t01200
  · exact t01201
  · exact t01202
  · exact t01210
  · exact t01211
  · exact t01212
  · exact t01220
  · exact t01221
  · exact t01222
  · exact t02000
  · exact t02001
  · exact t02002
  · exact t02010
  · exact t02011
  · exact t02012
  · exact t02020
  · exact t02021
  · exact t02022
  · exact t02100
  · exact t02101
  · exact t02102
  · exact t02110
  · exact t02111
  · exact t02112
  · exact t02120
  · exact t02121
  · exact t02122
  · exact t02200
  · exact t02201
  · exact t02202
  · exact t02210
  · exact t02211
  · exact t02212
  · exact t02220
  · exact t02221
  · exact t02222
  · exact t10000
  · exact t10001
  · exact t10002
  · exact t10010
  · exact t10011
  · exact t10012
  · exact t10020
  · exact t10021
  · exact t10022
  · exact t10100
  · exact t10101
  · exact t10102
  · exact t10110
  · exact t10111
  · exact t10112
  · exact t10120
  · exact t10121
  · exact t10122
  · exact t10200
  · exact t10201
  · exact t10202
  · exact t10210
  · exact t10211
  · exact t10212
  · exact t10220
  · exact t10221
  · exact t10222
  · exact t11000
  · exact t11001
  · exact t11002
  · exact t11010
  · exact t11011
  · exact t11012
  · exact t11020
  · exact t11021
  · exact t11022
  · exact t11100
  · exact t11101
  · exact t11102
  · exact t11110
  · exact t11111
  · exact t11112
  · exact t11120
  · exact t11121
  · exact t11122
  · exact t11200
  · exact t11201
  · exact t11202
  · exact t11210
  · exact t11211
  · exact t11212
  · exact t11220
  · exact t11221
  · exact t11222
  · exact t12000
  · exact t12001
  · exact t12002
  · exact t12010
  · exact t12011
  · exact t12012
  · exact t12020
  · exact t12021
  · exact t12022
  · exact t12100
  · exact t12101
  · exact t12102
  · exact t12110
  · exact t12111
  · exact t12112
  · exact t12120
  · exact t12121
  · exact t12122
  · exact t12200
  · exact t12201
  · exact t12202
  · exact t12210
  · exact t12211
  · exact t12212
  · exact t12220
  · exact t12221
  · exact t12222
  · exact t20000
  · exact t20001
  · exact t20002
  · exact t20010
  · exact t20011
  · exact t20012
  · exact t20020
  · exact t20021
  · exact t20022
  · exact t20100
  · exact t20101
  · exact t20102
  · exact t20110
  · exact t20111
  · exact t20112
  · exact t20120
  · exact t20121
  · exact t20122
  · exact t20200
  · exact t20201
  · exact t20202
  · exact t20210
  · exact t20211
  · exact t20212
  · exact t20220
  · exact t20221
  · exact t20222
  · exact t21000
  · exact t21001
  · exact t21002
  · exact t21010
  · exact t21011
  · exact t21012
  · exact t21020
  · exact t21021
  · exact t21022
  · exact t21100
  · exact t21101
  · exact t21102
  · exact t21110
  · exact t21111
  · exact t21112
  · exact t21120
  · exact t21121
  · exact t21122
  · exact t21200
  · exact t21201
  · exact t21202
  · exact t21210
  · exact t21211
  · exact t21212
  · exact t21220
  · exact t21221
  · exact t21222
  · exact t22000
  · exact t22001
  · exact t22002
  · exact t22010
  · exact t22011
  · exact t22012
  · exact t22020
  · exact t22021
  · exact t22022
  · exact t22100
  · exact t22101
  · exact t22102
  · exact t22110
  · exact t22111
  · exact t22112
  · exact t22120
  · exact t22121
  · exact t22122
  · exact t22200
  · exact t22201
  · exact t22202
  · exact t22210
  · exact t22211
  · exact t22212
  · exact t22220
  · exact t22221
  · exact t22222

theorem searchAll : ∀ Y : Fin 15 → Fin 3, ViolF Y := by
  intro Y
  refine search_sound 10 5 (pref5 (Y 0).val (Y 1).val (Y 2).val (Y 3).val (Y 4).val) rfl
    (top _ _ _ _ _) Y ?_
  intro g hg
  obtain ⟨g, hg15⟩ := g
  simp only at hg
  interval_cases g <;> simp [pref5]

theorem no_pmms : ¬ ∃ X : Fin 15 → Fin 3, IsPMMS vIdentical 1 X := by
  rintro ⟨X, hX⟩
  exact pmms_not_viol X hX (searchAll X)

theorem W'_anti : ∀ i < 3, ∀ a < 15, ∀ b < 15, a < b → W' i b < W' i a := by decide

end E12

open E12 in
theorem solution :
    (∀ i g, 0 < vIdentical i g) ∧ (∀ i g, ∃ k : ℕ, vIdentical i g = k) ∧
      CommonStrictRanking vIdentical ∧ ¬ ∃ X : Fin 15 → Fin 3, IsPMMS vIdentical 1 X := by
  refine ⟨?_, ?_, ?_, no_pmms⟩
  · intro i g
    rw [vId_eq]
    exact_mod_cast W'_pos i.val i.isLt g.val g.isLt
  · intro i g
    exact ⟨W' i.val g.val, vId_eq i g⟩
  · refine ⟨1, fun i a b hab => ?_⟩
    simp only [Equiv.Perm.coe_one, id_eq]
    rw [vId_eq, vId_eq]
    exact_mod_cast W'_anti i.val i.isLt a.val a.isLt b.val b.isLt hab
