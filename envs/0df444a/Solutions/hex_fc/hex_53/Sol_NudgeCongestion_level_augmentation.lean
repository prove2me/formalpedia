-- Prove2me | solution 1 for NudgeCongestion.level_augmentation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:15:56.659488+00:00
-- url     : https://prove2.me/submissions/80f5daa1-669f-41cf-b2c4-5bbcaf3b1c6f

import Mathlib
import Definitions.hex_c1.hex_91.Def_NudgeCongestion_CNA
import Definitions.hex_be.hex_c3.Def_NudgeCongestion_Cov

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace NudgeCongestion
namespace AugAux

open Finset

variable {S J : Type*} [Fintype S] [Fintype J] [DecidableEq S] [DecidableEq J]

theorem numNudges_insert (X : Finset (S × J)) (p : S × J) (hp : p ∉ X) (i : S) :
    numNudges (insert p X) i = numNudges X i + if i = p.1 then 1 else 0 := by
  unfold numNudges
  by_cases h : i = p.1
  · subst h; rw [Finset.filter_insert, if_pos rfl, Finset.card_insert_of_notMem (by simp [hp]), if_pos rfl]
  · rw [Finset.filter_insert, if_neg (fun h' => h h'.symm), if_neg h]; simp

theorem load_insert (X : Finset (S × J)) (p : S × J) (hp : p ∉ X) (j : J) :
    load (insert p X) j = load X j + if j = p.2 then 1 else 0 := by
  unfold load
  by_cases h : j = p.2
  · subst h; rw [Finset.filter_insert, if_pos rfl, Finset.card_insert_of_notMem (by simp [hp]), if_pos rfl]
  · rw [Finset.filter_insert, if_neg (fun h' => h h'.symm), if_neg h]; simp

theorem numNudges_erase (X : Finset (S × J)) (q : S × J) (hq : q ∈ X) (i : S) :
    numNudges (X.erase q) i + (if i = q.1 then 1 else 0) = numNudges X i := by
  unfold numNudges; rw [Finset.filter_erase]
  split_ifs with h
  · have hm : q ∈ X.filter (fun p => p.1 = i) := Finset.mem_filter.2 ⟨hq, h.symm⟩
    rw [Finset.card_erase_of_mem hm]
    have := Finset.card_pos.2 ⟨q, hm⟩; omega
  · rw [Finset.erase_eq_of_notMem (by simp; intro _; exact fun h' => h h'.symm)]; simp

theorem load_erase (X : Finset (S × J)) (q : S × J) (hq : q ∈ X) (j : J) :
    load (X.erase q) j + (if j = q.2 then 1 else 0) = load X j := by
  unfold load; rw [Finset.filter_erase]
  split_ifs with h
  · have hm : q ∈ X.filter (fun p => p.2 = j) := Finset.mem_filter.2 ⟨hq, h.symm⟩
    rw [Finset.card_erase_of_mem hm]
    have := Finset.card_pos.2 ⟨q, hm⟩; omega
  · rw [Finset.erase_eq_of_notMem (by simp; intro _; exact fun h' => h h'.symm)]; simp

theorem card_eq_sum (X : Finset (S × J)) : X.card = ∑ i : S, numNudges X i := by
  unfold numNudges
  exact Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))

theorem load_le_cbar (Z X : Finset (S × J)) (h : X ⊆ Z) (j : J) : load X j ≤ cbar Z j := by
  unfold load cbar; exact Finset.card_le_card (Finset.filter_subset_filter _ h)

theorem numNudges_le_card (X : Finset (S × J)) (i : S) : numNudges X i ≤ X.card := by
  unfold numNudges; exact Finset.card_filter_le _ _

theorem sum_Cov_eq (X : Finset (S × J)) (t : ℕ) :
    ∑ r ∈ Icc 1 t, Cov r X = ∑ i : S, min (numNudges X i) t := by
  unfold Cov
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.card_filter]
  have : (Icc 1 t).filter (fun r => r ≤ numNudges X i) = Icc 1 (min (numNudges X i) t) := by
    ext r; simp; omega
  rw [this]; simp

/-- Exchange step (augmenting path, by induction on `|Y \ X|`). -/
theorem exchange (Z : Finset (S × J)) (C : J → ℕ) : ∀ (n : ℕ) (X Y : Finset (S × J)),
    (Y \ X).card = n → IsFeasible Z C X → IsFeasible Z C Y → ∀ i0 : S,
    numNudges X i0 < numNudges Y i0 →
    ∃ X' : Finset (S × J), IsFeasible Z C X' ∧
      ((∀ i, numNudges X' i = numNudges X i + if i = i0 then 1 else 0) ∨
       ∃ l, numNudges Y l < numNudges X l ∧
         ∀ i, numNudges X' i + (if i = l then 1 else 0) =
           numNudges X i + if i = i0 then 1 else 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro X Y hn hX hY i0 hlt
  -- an edge of Y \ X at i0
  obtain ⟨p, hpY, hpX, hp1⟩ : ∃ p ∈ Y, p ∉ X ∧ p.1 = i0 := by
    by_contra hcon
    push_neg at hcon
    have : Y.filter (fun p => p.1 = i0) ⊆ X.filter (fun p => p.1 = i0) := by
      intro p hp; rw [Finset.mem_filter] at hp ⊢
      exact ⟨by by_contra h; exact hcon p hp.1 h hp.2, hp.2⟩
    have := Finset.card_le_card this
    unfold numNudges at hlt; omega
  by_cases hcap : load X p.2 < C p.2
  · -- free capacity: add p
    refine ⟨insert p X, ⟨Finset.insert_subset (hY.1 hpY) hX.1, fun j hj => ?_⟩, Or.inl fun i => ?_⟩
    · rw [load_insert X p hpX]
      split_ifs with h
      · subst h; omega
      · simpa using hX.2 j hj
    · rw [numNudges_insert X p hpX, hp1]
  · -- saturated: find q ∈ X \ Y at the same program
    have hjP : p.2 ∈ elig Z := Finset.mem_image.2 ⟨p, hY.1 hpY, rfl⟩
    have hYle := hY.2 p.2 hjP
    obtain ⟨q, hqX, hqY, hq2⟩ : ∃ q ∈ X, q ∉ Y ∧ q.2 = p.2 := by
      by_contra hcon
      push_neg at hcon
      have hsub : X.filter (fun r => r.2 = p.2) ⊂ Y.filter (fun r => r.2 = p.2) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨p, Finset.mem_filter.2 ⟨hpY, rfl⟩, fun h => hpX (Finset.mem_filter.1 h).1⟩
        · intro r hr; rw [Finset.mem_filter] at hr ⊢
          exact ⟨by by_contra h; exact hcon r hr.1 h hr.2, hr.2⟩
      have := Finset.card_lt_card hsub
      unfold load at hcap hYle; omega
    have hqp : q.1 ≠ i0 := by
      intro h; apply hpX; have : q = p := Prod.ext (h.trans hp1.symm) hq2; rw [← this]; exact hqX
    set i1 := q.1 with hi1
    have hpXe : p ∉ X.erase q := fun h => hpX (Finset.mem_of_mem_erase h)
    set X1 := insert p (X.erase q) with hX1
    have hX1f : IsFeasible Z C X1 := by
      refine ⟨Finset.insert_subset (hY.1 hpY) ((Finset.erase_subset _ _).trans hX.1), fun j hj => ?_⟩
      have h1 := load_insert (X.erase q) p hpXe j
      have h2 := load_erase X q hqX j
      have h3 := hX.2 j hj
      rw [h1]; rw [hq2] at h2; split_ifs at h1 h2 ⊢ <;> omega
    have hk1 : ∀ i, numNudges X1 i + (if i = i1 then 1 else 0) =
        numNudges X i + if i = i0 then 1 else 0 := by
      intro i
      have h1 := numNudges_insert (X.erase q) p hpXe i
      have h2 := numNudges_erase X q hqX i
      rw [hp1] at h1; rw [h1]; rw [← h2]; ring
    by_cases hsink : numNudges Y i1 < numNudges X i1
    · exact ⟨X1, hX1f, Or.inr ⟨i1, hsink, hk1⟩⟩
    · push_neg at hsink
      have hlt1 : numNudges X1 i1 < numNudges Y i1 := by
        have := hk1 i1; simp only [if_true, if_neg (Ne.symm hqp)] at this
        rw [if_neg (show i1 ≠ i0 from hqp)] at this; omega
      have hcard : (Y \ X1).card < n := by
        rw [← hn]; apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨p, Finset.mem_sdiff.2 ⟨hpY, hpX⟩, fun h => (Finset.mem_sdiff.1 h).2 (Finset.mem_insert_self _ _)⟩
        · intro r hr
          rw [Finset.mem_sdiff] at hr ⊢
          refine ⟨hr.1, fun hrX => hr.2 (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨?_, hrX⟩))⟩
          rintro rfl; exact hqY hr.1
      obtain ⟨X', hX'f, hX'⟩ := ih _ hcard X1 Y rfl hX1f hY i1 hlt1
      refine ⟨X', hX'f, ?_⟩
      rcases hX' with h | ⟨l, hl, h⟩
      · left; intro i
        have a := h i; have b := hk1 i
        split_ifs at a b ⊢ <;> omega
      · right
        refine ⟨l, ?_, fun i => (h i).trans (hk1 i)⟩
        have b := hk1 l
        by_cases hl1 : l = i1
        · subst hl1; omega
        · by_cases hl0 : l = i0
          · subst hl0; simp only [if_neg hl1, if_true] at b; omega
          · simp only [if_neg hl1, if_neg hl0] at b; omega

theorem trim (Y : Finset (S × J)) (t : ℕ) :
    ∃ Y0 ⊆ Y, ∀ i, numNudges Y0 i = min (numNudges Y i) t := by
  have h : ∀ i : S, ∃ s ⊆ Y.filter (fun p => p.1 = i), s.card = min (numNudges Y i) t :=
    fun i => Finset.exists_subset_card_eq (min_le_left _ _)
  choose s hs hcard using h
  refine ⟨univ.biUnion s, fun p hp => ?_, fun i => ?_⟩
  · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 hp
    exact (Finset.mem_filter.1 (hs i hi)).1
  · rw [← hcard i]; unfold numNudges; congr 1
    ext p; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨i', hi'⟩, rfl⟩
      have := (Finset.mem_filter.1 (hs i' hi')).2; rw [this]; exact hi'
    · intro hp; exact ⟨⟨i, hp⟩, (Finset.mem_filter.1 (hs i hp)).2⟩

theorem sum_add_ind (f : S → ℕ) (m : S) :
    ∑ i : S, (f i + if i = m then 1 else 0) = ∑ i : S, f i + 1 := by
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' univ m (fun _ => 1)]; simp

theorem feasible_of_subset (Z : Finset (S × J)) (C : J → ℕ) (X Y : Finset (S × J))
    (hX : IsFeasible Z C X) (h : Y ⊆ X) : IsFeasible Z C Y :=
  ⟨h.trans hX.1, fun j hj => le_trans
    (by unfold load; exact Finset.card_le_card (Finset.filter_subset_filter _ h)) (hX.2 j hj)⟩

/-- Level-`t` augmentation: if `Xs` has smaller `t`-th prefix coverage than some feasible `X`,
then a single augmenting move raises a student below level `t`, either alone or by taking a
nudge from a student above level `t`. -/
theorem level_aug (Z : Finset (S × J)) (C : J → ℕ) (Xs X : Finset (S × J))
    (hXs : IsFeasible Z C Xs) (hX : IsFeasible Z C X) (t : ℕ)
    (h : ∑ r ∈ Icc 1 t, Cov r Xs < ∑ r ∈ Icc 1 t, Cov r X) :
    ∃ (X' : Finset (S × J)) (i0 : S), IsFeasible Z C X' ∧ numNudges Xs i0 < t ∧
      ((∀ i, numNudges X' i = numNudges Xs i + if i = i0 then 1 else 0) ∨
       ∃ l, t < numNudges Xs l ∧
         ∀ i, numNudges X' i + (if i = l then 1 else 0) =
           numNudges Xs i + if i = i0 then 1 else 0) := by
  classical
  rw [sum_Cov_eq, sum_Cov_eq] at h
  set Pt := ∑ i : S, min (numNudges Xs i) t with hPt
  let D : Finset (S × J) → ℕ := fun Y =>
    ∑ i : S, ((numNudges Xs i - numNudges Y i) + (numNudges Y i - numNudges Xs i))
  let cand := (feasibleSet Z C).filter (fun Y => (∀ i, numNudges Y i ≤ t) ∧ Pt < Y.card)
  have memc : ∀ Y, Y ∈ cand ↔ IsFeasible Z C Y ∧ (∀ i, numNudges Y i ≤ t) ∧ Pt < Y.card := by
    intro Y
    simp only [cand, feasibleSet, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨_, hf⟩, h2⟩; exact ⟨hf, h2⟩
    · rintro ⟨hf, h2⟩; exact ⟨⟨hf.1, hf⟩, h2⟩
  have hne : cand.Nonempty := by
    obtain ⟨Y0, hY0, hk⟩ := trim X t
    refine ⟨Y0, (memc Y0).2 ⟨feasible_of_subset Z C X Y0 hX hY0, fun i => by rw [hk]; exact min_le_right _ _, ?_⟩⟩
    rw [card_eq_sum]; simp only [hk]; exact h
  obtain ⟨Y, hYc, hYmin⟩ := Finset.exists_min_image cand D hne
  obtain ⟨hYf, hYcap, hYcard⟩ := (memc Y).1 hYc
  obtain ⟨i0, hi0⟩ : ∃ i0, numNudges Xs i0 < numNudges Y i0 := by
    by_contra hcon; push_neg at hcon
    have : Y.card ≤ Pt := by
      rw [card_eq_sum]; exact Finset.sum_le_sum fun i _ => le_min (hcon i) (hYcap i)
    omega
  obtain ⟨X', hX'f, hX'⟩ := exchange Z C _ Xs Y rfl hXs hYf i0 hi0
  have hi0t : numNudges Xs i0 < t := lt_of_lt_of_le hi0 (hYcap i0)
  rcases hX' with ha | ⟨l, hl, hrel⟩
  · exact ⟨X', i0, hX'f, hi0t, Or.inl ha⟩
  by_cases htl : t < numNudges Xs l
  · exact ⟨X', i0, hX'f, hi0t, Or.inr ⟨l, htl, hrel⟩⟩
  exfalso
  push_neg at htl
  obtain ⟨Y', hY'f, hY'⟩ := exchange Z C _ Y Xs rfl hYf hXs l hl
  rcases hY' with ha | ⟨m, hm, hrel'⟩
  · have hc : Y' ∈ cand := by
      refine (memc Y').2 ⟨hY'f, fun i => ?_, ?_⟩
      · have e1 := ha i; have e2 := hYcap i
        by_cases hi : i = l
        · subst hi; simp at e1; omega
        · simp [hi] at e1; omega
      · rw [card_eq_sum]; simp only [ha]; rw [sum_add_ind, ← card_eq_sum]; omega
    have h1 := hYmin Y' hc
    have h2 : D Y' < D Y := by
      apply Finset.sum_lt_sum
      · intro i _
        have e1 := ha i
        skip
        by_cases hi : i = l
        · subst hi; simp at e1; omega
        · simp [hi] at e1; omega
      · exact ⟨l, Finset.mem_univ _, by have e1 := ha l; simp at e1; omega⟩
    omega
  · have hml : m ≠ l := by rintro rfl; omega
    have hc : Y' ∈ cand := by
      refine (memc Y').2 ⟨hY'f, fun i => ?_, ?_⟩
      · have := hrel' i; have := hYcap i
        by_cases h1 : i = m
        · subst h1; simp [hml] at *; omega
        · by_cases h2 : i = l
          · subst h2; simp [h1] at *; omega
          · simp [h1, h2] at *; omega
      · have e : ∑ i : S, (numNudges Y' i + if i = m then 1 else 0) =
            ∑ i : S, (numNudges Y i + if i = l then 1 else 0) := Finset.sum_congr rfl fun i _ => hrel' i
        rw [sum_add_ind, sum_add_ind] at e
        rw [card_eq_sum]; rw [card_eq_sum] at hYcard; omega
    have h1 := hYmin Y' hc
    have h2 : D Y' < D Y := by
      apply Finset.sum_lt_sum
      · intro i _
        have := hrel' i
        skip
        by_cases h1 : i = m
        · subst h1; simp [hml] at this; omega
        · by_cases h2 : i = l
          · subst h2; simp [h1] at this; omega
          · simp [h1, h2] at this; omega
      · refine ⟨l, Finset.mem_univ _, ?_⟩
        have := hrel' l; simp [Ne.symm hml] at this; omega
    omega

end AugAux
end NudgeCongestion

open NudgeCongestion in
theorem solution {S J : Type*} [Fintype S] [Fintype J] [DecidableEq S] [DecidableEq J]
    (Z : Finset (S × J)) (C : J → ℕ) (Xs X : Finset (S × J))
    (hXs : IsFeasible Z C Xs) (hX : IsFeasible Z C X) (t : ℕ)
    (h : ∑ r ∈ Finset.Icc 1 t, Cov r Xs < ∑ r ∈ Finset.Icc 1 t, Cov r X) :
    ∃ (X' : Finset (S × J)) (i0 : S), IsFeasible Z C X' ∧ numNudges Xs i0 < t ∧
      ((∀ i, numNudges X' i = numNudges Xs i + if i = i0 then 1 else 0) ∨
       ∃ l, t < numNudges Xs l ∧
         ∀ i, numNudges X' i + (if i = l then 1 else 0) =
           numNudges Xs i + if i = i0 then 1 else 0) :=
  AugAux.level_aug Z C Xs X hXs hX t h
