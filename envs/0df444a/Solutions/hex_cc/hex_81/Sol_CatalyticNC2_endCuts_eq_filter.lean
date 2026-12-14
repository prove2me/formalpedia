-- Prove2me | solution 1 for CatalyticNC2.endCuts_eq_filter
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T09:44:39.647461+00:00
-- url     : https://prove2.me/submissions/1366ca24-c8c9-4fba-aa5a-9bb95e9c202f

import Mathlib
import Definitions.hex_13.hex_1d.Def_CatalyticNC2_Circuit
import Definitions.hex_f4.hex_44.Def_CatalyticNC2_Rounds
import Definitions.hex_81.hex_5f.Def_CatalyticNC2_Slab
import Definitions.hex_8b.hex_ee.Def_CatalyticNC2_Intervals
import Definitions.hex_a8.hex_85.Def_CatalyticNC2_Tables
import Definitions.hex_f8.hex_6c.Def_CatalyticNC2_Schedule
import Definitions.hex_ac.hex_72.Def_CatalyticNC2_Translator
import Definitions.hex_11.hex_83.Def_CatalyticNC2_SlabRecursion
import Definitions.hex_ca.hex_02.Def_CatalyticNC2_Algorithm
import Definitions.hex_55.hex_a5.Def_CatalyticNC2_Layout
open CatalyticNC2

namespace CatalyticNC2.Sol_endCuts_eq_filter

/-- Number of entries of `l` that are `< c`. -/
def cnt (l : List ℕ) (c : ℕ) : ℕ := (l.filter (· < c)).length

theorem cnt_cons (a : ℕ) (l : List ℕ) (c : ℕ) :
    cnt (a :: l) c = (if a < c then 1 else 0) + cnt l c := by
  unfold cnt
  by_cases h : a < c <;> simp [h]
  omega

theorem cnt_zero (l : List ℕ) : cnt l 0 = 0 := by
  unfold cnt; simp

theorem cnt_succ {l : List ℕ} (hl : l.Nodup) (c : ℕ) :
    cnt l (c + 1) = cnt l c + if c ∈ l then 1 else 0 := by
  induction l with
  | nil => simp [cnt]
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [cnt_cons, cnt_cons, ih hl.2]
    by_cases hca : c = a
    · subst hca
      simp [hl.1]
      omega
    · have hm : (c ∈ a :: t) ↔ c ∈ t := by simp [hca]
      simp only [hm]
      split_ifs <;> omega

theorem cnt_of_all_lt {l : List ℕ} {c : ℕ} (h : ∀ x ∈ l, x < c) : cnt l c = l.length := by
  unfold cnt
  rw [List.filter_eq_self.2]
  simpa using h

theorem cnt_of_all_ge {l : List ℕ} {c : ℕ} (h : ∀ x ∈ l, c ≤ x) : cnt l c = 0 := by
  unfold cnt
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro x hx
  simpa using h x hx

/-- Split a list into consecutive pairs. -/
def pairs : List ℕ → List (ℕ × ℕ)
  | a :: b :: t => (a, b) :: pairs t
  | _ => []

theorem flat_pairs : ∀ (l : List ℕ), l.length % 2 = 0 →
    (pairs l).flatMap (fun p => [p.1, p.2]) = l
  | [], _ => rfl
  | [a], h => by simp at h
  | a :: b :: t, h => by
    have ht : t.length % 2 = 0 := by simp at h; omega
    simp [pairs, flat_pairs t ht]

theorem length_pairs : ∀ (l : List ℕ), l.length % 2 = 0 → 2 * (pairs l).length = l.length
  | [], _ => rfl
  | [a], h => by simp at h
  | a :: b :: t, h => by
    have ht : t.length % 2 = 0 := by simp at h; omega
    have := length_pairs t ht
    simp [pairs]
    omega

theorem zip_fst_snd (l : List (ℕ × ℕ)) : (l.map Prod.fst).zip (l.map Prod.snd) = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

theorem fsts_sublist : ∀ (l : List ℕ), ((pairs l).map Prod.fst).Sublist l
  | [] => by simp [pairs]
  | [a] => by simp [pairs]
  | a :: b :: t => by
    simp only [pairs, List.map_cons]
    exact List.Sublist.cons_cons a (List.Sublist.cons b (fsts_sublist t))

theorem snds_sublist : ∀ (l : List ℕ), ((pairs l).map Prod.snd).Sublist l
  | [] => by simp [pairs]
  | [a] => by simp [pairs]
  | a :: b :: t => by
    simp only [pairs, List.map_cons]
    exact List.Sublist.cons a (List.Sublist.cons_cons b (snds_sublist t))

theorem mem_pairs : ∀ (l : List ℕ), l.Pairwise (· < ·) → l.length % 2 = 0 → ∀ x,
    (x ∈ (pairs l).map Prod.fst ↔ x ∈ l ∧ cnt l x % 2 = 0) ∧
    (x ∈ (pairs l).map Prod.snd ↔ x ∈ l ∧ cnt l x % 2 = 1)
  | [], _, _, x => by simp [pairs]
  | [a], _, h, _ => by simp at h
  | a :: b :: t, hp, h, x => by
    have ht : t.length % 2 = 0 := by simp at h; omega
    rw [List.pairwise_cons, List.pairwise_cons] at hp
    obtain ⟨ha, hb, hpt⟩ := hp
    have ih := mem_pairs t hpt ht x
    have hab : a < b := ha b (by simp)
    have hc : cnt (a :: b :: t) x =
        (if a < x then 1 else 0) + ((if b < x then 1 else 0) + cnt t x) := by
      rw [cnt_cons, cnt_cons]
    have hxt : x ∈ t → a < x ∧ b < x := fun hx => ⟨ha x (by simp [hx]), hb x hx⟩
    have hta : x ≤ b → cnt t x = 0 := fun hxb =>
      cnt_of_all_ge (fun y hy => by have := hb y hy; omega)
    simp only [pairs, List.map_cons, List.mem_cons]
    rw [ih.1, ih.2, hc]
    constructor
    · constructor
      · rintro (hxa | ⟨hx, he⟩)
        · refine ⟨Or.inl hxa, ?_⟩
          rw [hta (by omega)]
          split_ifs <;> omega
        · obtain ⟨h1, h2⟩ := hxt hx
          refine ⟨Or.inr (Or.inr hx), ?_⟩
          rw [if_pos h1, if_pos h2]; omega
      · rintro ⟨hxa | hxb | hx, he⟩
        · exact Or.inl hxa
        · exfalso
          rw [hta (by omega)] at he
          split_ifs at he <;> omega
        · obtain ⟨h1, h2⟩ := hxt hx
          rw [if_pos h1, if_pos h2] at he
          exact Or.inr ⟨hx, by omega⟩
    · constructor
      · rintro (hxb | ⟨hx, he⟩)
        · refine ⟨Or.inr (Or.inl hxb), ?_⟩
          rw [hta (by omega)]
          split_ifs <;> omega
        · obtain ⟨h1, h2⟩ := hxt hx
          refine ⟨Or.inr (Or.inr hx), ?_⟩
          rw [if_pos h1, if_pos h2]; omega
      · rintro ⟨hxa | hxb | hx, he⟩
        · exfalso
          rw [hta (by omega)] at he
          split_ifs at he <;> omega
        · exact Or.inl hxb
        · obtain ⟨h1, h2⟩ := hxt hx
          rw [if_pos h1, if_pos h2] at he
          exact Or.inr ⟨hx, by omega⟩

/-- Positions of `X`, as naturals. -/
def S {w : ℕ} (X : Finset (Fin w)) : Finset ℕ := X.image fun x => x.val

/-- Positions of `X`, shifted by one. -/
def S1 {w : ℕ} (X : Finset (Fin w)) : Finset ℕ := X.image fun x => x.val + 1

/-- The boundary cuts of `X`, increasing. -/
def F {w : ℕ} (X : Finset (Fin w)) : List ℕ :=
  (List.range (w + 1)).filter fun c =>
    decide (c ∈ X.image fun x => x.val + 1) != decide (c ∈ X.image fun x => x.val)

def Lset {w : ℕ} (X : Finset (Fin w)) : Finset ℕ :=
  (X.filter fun x => ∀ y ∈ X, y.val + 1 ≠ x.val).image fun x => x.val

def Rset {w : ℕ} (X : Finset (Fin w)) : Finset ℕ :=
  (X.filter fun x => ∀ y ∈ X, x.val + 1 ≠ y.val).image fun x => x.val + 1

theorem endCuts_def {w : ℕ} (X : Finset (Fin w)) :
    endCuts X = (((Lset X).sort (· ≤ ·)).zip ((Rset X).sort (· ≤ ·))).flatMap
      fun p => [p.1, p.2] := rfl

section
variable {w : ℕ} (X : Finset (Fin w))

theorem mem_S {c : ℕ} : c ∈ S X ↔ ∃ x ∈ X, x.val = c := by
  unfold S; simp

theorem mem_S1' {c : ℕ} : c ∈ S1 X ↔ ∃ x ∈ X, x.val + 1 = c := by
  unfold S1; simp

theorem mem_S1 {c : ℕ} : c + 1 ∈ S1 X ↔ c ∈ S X := by
  rw [mem_S, mem_S1']; simp

theorem zero_notin_S1 : 0 ∉ S1 X := by
  rw [mem_S1']; simp

theorem S_lt {c : ℕ} (h : c ∈ S X) : c < w := by
  rw [mem_S] at h; obtain ⟨x, _, rfl⟩ := h; exact x.2

theorem S1_le {c : ℕ} (h : c ∈ S1 X) : c ≤ w := by
  rw [mem_S1'] at h; obtain ⟨x, _, rfl⟩ := h; exact x.2

theorem mem_F {c : ℕ} : c ∈ F X ↔ c ≤ w ∧ ¬ (c ∈ S1 X ↔ c ∈ S X) := by
  unfold F S1 S
  rw [List.mem_filter, List.mem_range]
  by_cases h1 : c ∈ X.image fun x => x.val + 1 <;>
    by_cases h2 : c ∈ X.image fun x => x.val <;>
    simp [h1, h2, -Finset.mem_image]

theorem F_pairwise : (F X).Pairwise (· < ·) := List.pairwise_lt_range.filter _

theorem F_nodup : (F X).Nodup := (F_pairwise X).imp (fun h => Nat.ne_of_lt h)

theorem F_lt {c : ℕ} (h : c ∈ F X) : c < w + 1 := by
  have := ((mem_F X).1 h).1; omega

theorem parity : ∀ c, c ≤ w + 1 → (cnt (F X) c % 2 = 1 ↔ c ∈ S1 X) := by
  intro c
  induction c with
  | zero =>
    intro _
    rw [cnt_zero]
    simp [zero_notin_S1 X]
  | succ c ih =>
    intro hc
    have ih' := ih (by omega)
    rw [cnt_succ (F_nodup X), mem_S1]
    have hm := mem_F X (c := c)
    by_cases hF : c ∈ F X
    · rw [if_pos hF]
      have h3 := (hm.1 hF).2
      by_cases h1 : c ∈ S1 X
      · have := ih'.2 h1
        have h2 : c ∉ S X := fun h2 => h3 ⟨fun _ => h2, fun _ => h1⟩
        constructor
        · intro; omega
        · intro h; exact absurd h h2
      · have h2 : c ∈ S X := by
          by_contra h2
          exact h3 ⟨fun h => absurd h h1, fun h => absurd h h2⟩
        have : ¬ cnt (F X) c % 2 = 1 := fun h => h1 (ih'.1 h)
        constructor
        · intro; exact h2
        · intro; omega
    · rw [if_neg hF, Nat.add_zero, ih']
      by_contra hne
      exact hF (hm.2 ⟨by omega, hne⟩)

theorem F_even : (F X).length % 2 = 0 := by
  have h1 : cnt (F X) (w + 1) = (F X).length := cnt_of_all_lt (fun c hc => F_lt X hc)
  have h2 := parity X (w + 1) le_rfl
  rw [mem_S1, h1] at h2
  have h3 : w ∉ S X := fun h => by have := S_lt X h; omega
  have : ¬ (F X).length % 2 = 1 := fun h => h3 (h2.1 h)
  omega

theorem mem_Lset {c : ℕ} : c ∈ Lset X ↔ c ∈ S X ∧ c ∉ S1 X := by
  rw [mem_S, mem_S1']
  unfold Lset
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨a, ⟨ha, h⟩, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, by rintro ⟨y, hy, hyx⟩; exact h y hy hyx⟩
  · rintro ⟨⟨a, ha, rfl⟩, h⟩
    exact ⟨a, ⟨ha, fun y hy hyx => h ⟨y, hy, hyx⟩⟩, rfl⟩

theorem mem_Rset {c : ℕ} : c ∈ Rset X ↔ c ∈ S1 X ∧ c ∉ S X := by
  rw [mem_S, mem_S1']
  unfold Rset
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨a, ⟨ha, h⟩, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, by rintro ⟨y, hy, hyx⟩; exact h y hy hyx.symm⟩
  · rintro ⟨⟨a, ha, rfl⟩, h⟩
    exact ⟨a, ⟨ha, fun y hy hyx => h ⟨y, hy, hyx.symm⟩⟩, rfl⟩

theorem fsts_eq : (pairs (F X)).map Prod.fst = (Lset X).sort (· ≤ ·) := by
  have hs : ((pairs (F X)).map Prod.fst).Pairwise (· < ·) :=
    (F_pairwise X).sublist (fsts_sublist _)
  refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (hs.imp le_of_lt)
    (Finset.pairwise_sort _ _) ?_
  refine (List.perm_ext_iff_of_nodup (hs.imp (fun h => Nat.ne_of_lt h))
    (Finset.sort_nodup _ _)).2 (fun c => ?_)
  rw [Finset.mem_sort, (mem_pairs _ (F_pairwise X) (F_even X) c).1, mem_Lset, mem_F]
  constructor
  · rintro ⟨⟨hc, hne⟩, he⟩
    have h1 : c ∉ S1 X := fun h => by
      have := (parity X c (by omega)).2 h; omega
    refine ⟨?_, h1⟩
    by_contra h2
    exact hne ⟨fun h => absurd h h1, fun h => absurd h h2⟩
  · rintro ⟨h2, h1⟩
    have hc := S_lt X h2
    refine ⟨⟨by omega, fun h => h1 (h.2 h2)⟩, ?_⟩
    have : ¬ cnt (F X) c % 2 = 1 := fun h => h1 ((parity X c (by omega)).1 h)
    omega

theorem snds_eq : (pairs (F X)).map Prod.snd = (Rset X).sort (· ≤ ·) := by
  have hs : ((pairs (F X)).map Prod.snd).Pairwise (· < ·) :=
    (F_pairwise X).sublist (snds_sublist _)
  refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (hs.imp le_of_lt)
    (Finset.pairwise_sort _ _) ?_
  refine (List.perm_ext_iff_of_nodup (hs.imp (fun h => Nat.ne_of_lt h))
    (Finset.sort_nodup _ _)).2 (fun c => ?_)
  rw [Finset.mem_sort, (mem_pairs _ (F_pairwise X) (F_even X) c).2, mem_Rset, mem_F]
  constructor
  · rintro ⟨⟨hc, hne⟩, he⟩
    have h1 : c ∈ S1 X := (parity X c (by omega)).1 he
    exact ⟨h1, fun h2 => hne ⟨fun _ => h2, fun _ => h1⟩⟩
  · rintro ⟨h1, h2⟩
    have hc := S1_le X h1
    exact ⟨⟨hc, fun h => h2 (h.1 h1)⟩, (parity X c (by omega)).2 h1⟩

theorem endCuts_eq_F : endCuts X = F X := by
  rw [endCuts_def, ← fsts_eq X, ← snds_eq X, zip_fst_snd, flat_pairs _ (F_even X)]

theorem cnt_le (l : List ℕ) (c : ℕ) : (l.filter (· ≤ c)).length = cnt l (c + 1) := by
  unfold cnt
  congr 1
  apply List.filter_congr
  intro y _
  simp

theorem mem_iff (x : Fin w) :
    x ∈ X ↔ ((endCuts X).filter (· ≤ x.val)).length % 2 = 1 := by
  rw [endCuts_eq_F, cnt_le, parity X _ (by omega), mem_S1, mem_S]
  constructor
  · intro h; exact ⟨x, h, rfl⟩
  · rintro ⟨y, hy, hyx⟩
    rwa [Fin.ext hyx] at hy

end

end CatalyticNC2.Sol_endCuts_eq_filter

open CatalyticNC2.Sol_endCuts_eq_filter in
theorem solution {w : ℕ} (X : Finset (Fin w)) :
    endCuts X =
      (List.range (w + 1)).filter fun c =>
        decide (c ∈ X.image fun x => x.val + 1) != decide (c ∈ X.image fun x => x.val) :=
  endCuts_eq_F X
