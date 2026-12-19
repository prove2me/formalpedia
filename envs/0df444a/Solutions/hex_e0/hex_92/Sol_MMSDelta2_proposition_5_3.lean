-- Prove2me | solution 1 for MMSDelta2.proposition_5_3
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:40:34.633065+00:00
-- url     : https://prove2.me/submissions/a5ba3c6f-d8fc-4f10-83fe-5464b7f6d6dd

import Mathlib
import Definitions.hex_e5.hex_18.Def_MMSDelta2_KPW

open MMSDelta2 Finset

set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

private abbrev Cell := Fin 5 × Fin 5

private def wt (p : Cell) : ℕ := kpwA p.1 p.2

private def cells : List Cell :=
  [(0, 0), (1, 1), (2, 2), (3, 3), (4, 3), (3, 4), (2, 4), (4, 2), (1, 4), (4, 1),
   (4, 4), (0, 4), (4, 0), (3, 2), (2, 3), (2, 1), (1, 2), (1, 0), (0, 1)]

-- Keep the weight of the unused suffix so that impossible branches terminate early.
private def collect : List Cell → ℕ → ℕ → List (Finset Cell)
  | [], _, k => if k = 0 then [∅] else []
  | p :: ps, total, k =>
    if total < k then [] else
      (if wt p ≤ k then
        (collect ps (total - wt p) (k - wt p)).map (insert p)
       else []) ++ collect ps (total - wt p) k

private lemma complete (ps : List Cell) (hd : ps.Nodup) (X : Finset Cell)
    (hx : X ⊆ ps.toFinset) (total k : ℕ)
    (ht : ∑ p ∈ ps.toFinset, wt p = total) (hk : ∑ p ∈ X, wt p = k) :
    X ∈ collect ps total k := by
  induction ps generalizing X total k with
  | nil =>
    simp at hx
    subst X
    simp at hk
    simp [collect, ← hk]
  | cons p ps ih =>
    have hle : k ≤ total := by rw [← ht, ← hk]; exact sum_le_sum_of_subset hx
    obtain ⟨hp, hps⟩ := List.nodup_cons.mp hd
    rw [List.toFinset_cons, sum_insert (by simpa using hp)] at ht
    have ht' : ∑ a ∈ ps.toFinset, wt a = total - wt p := by omega
    rw [collect, if_neg (not_lt.mpr hle), List.mem_append]
    rw [List.toFinset_cons] at hx
    by_cases h : p ∈ X
    · left
      have he := sum_erase_add X wt h
      rw [if_pos (show wt p ≤ k by omega), List.mem_map]
      refine ⟨X.erase p, ih hps _ ?_ _ _ ht' (by omega), insert_erase h⟩
      intro a ha
      exact (mem_insert.mp (hx (mem_erase.mp ha).2)).resolve_left (mem_erase.mp ha).1
    · right
      refine ih hps X ?_ _ _ ht' hk
      intro a ha
      exact (mem_insert.mp (hx ha)).resolve_left (by rintro rfl; exact h ha)

private theorem catalogue (X : Finset Cell) (hx : X ⊆ cells.toFinset)
    (k : ℕ) (hk : ∑ p ∈ X, wt p = k) : X ∈ collect cells (5 * kpwAlpha) k :=
  complete cells (by decide +kernel) X hx _ _ (by decide +kernel) hk

private def bundles : List (Finset Cell) :=
  [{(0, 0), (0, 4), (0, 1)},
    {(0, 0), (4, 0), (1, 0)},
    {(1, 1), (1, 4), (1, 2), (1, 0)},
    {(1, 1), (4, 1), (2, 1), (0, 1)},
    {(1, 1), (0, 4), (4, 0), (1, 0), (0, 1)},
    {(2, 2), (2, 4), (2, 3), (2, 1)},
    {(2, 2), (4, 2), (3, 2), (1, 2)},
    {(2, 2), (1, 4), (4, 1), (2, 1), (1, 2), (1, 0), (0, 1)},
    {(3, 3), (4, 3), (2, 3)},
    {(3, 3), (3, 4), (3, 2)},
    {(3, 3), (2, 4), (4, 2), (3, 2), (2, 3), (2, 1), (1, 2)},
    {(4, 3), (3, 4), (3, 2), (2, 3)},
    {(4, 3), (4, 2), (4, 1), (4, 4), (4, 0)},
    {(3, 4), (2, 4), (1, 4), (4, 4), (0, 4)}]

private lemma units : collect cells (5 * kpwAlpha) kpwAlpha = bundles := by
  decide +kernel

private lemma checkBundles (P : Finset Cell → Prop) [DecidablePred P]
    (h : bundles.all (fun B => decide (P B)) = true) : ∀ B ∈ bundles, P B := by
  simpa only [List.all_eq_true, decide_eq_true_eq] using h

private lemma rigid (X : Fin 5 → Finset Cell) (hX : IsPartitionOf cells.toFinset X)
    (hs : ∀ t, X t ∈ bundles) : IsRowOrColPartition cells.toFinset X := by
  -- The corner can only lie in the last row or the last column.
  have corner : ∀ B ∈ bundles, (4,4) ∈ B →
      B = rowSet cells.toFinset 4 ∨ B = colSet cells.toFinset 4 := by
    apply checkBundles
    decide +kernel
  have row : ∀ B ∈ bundles, Disjoint B (rowSet cells.toFinset 4) →
      ∃ i, B = rowSet cells.toFinset i := by
    apply checkBundles
    decide +kernel
  have col : ∀ B ∈ bundles, Disjoint B (colSet cells.toFinset 4) →
      ∃ i, B = colSet cells.toFinset i := by
    apply checkBundles
    decide +kernel
  have hc : (4,4) ∈ univ.biUnion X := by rw [hX.2]; decide +kernel
  obtain ⟨t, _, ht⟩ := mem_biUnion.mp hc
  have finish (L : Fin 5 → Finset Cell) (hl : ∀ i, (L i).Nonempty)
      (hu : ∀ B ∈ bundles, Disjoint B (L 4) → ∃ i, B = L i) (he : X t = L 4) :
      ∃ π : Equiv.Perm (Fin 5), ∀ i, X i = L (π i) := by
    have covers (i : Fin 5) : ∃ j, X i = L j := by
      by_cases hi : i = t
      · exact ⟨4, hi ▸ he⟩
      · exact hu _ (hs i) (he ▸ hX.1 hi)
    choose f hf using covers
    have inj : Function.Injective f := by
      intro i j hij
      by_contra h
      have hd : Disjoint (X i) (X j) := hX.1 h
      rw [hf i, hf j, hij] at hd
      exact (hl (f j)).ne_empty (disjoint_self.mp hd)
    exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj, rfl⟩), hf⟩
  rcases corner _ (hs t) ht with he|he
  · exact Or.inl (finish (rowSet cells.toFinset) (by decide +kernel) row he)
  · exact Or.inr (finish (colSet cells.toFinset) (by decide +kernel) col he)

private lemma support : kpwAplus = cells.toFinset := by decide +kernel

private lemma fullPartition (X : Fin 5 → Finset Cell) (hX : IsPartitionOf kpwAplus X)
    (h : ∀ t, kpwAlpha ≤ ∑ p ∈ X t, wt p) : IsRowOrColPartition kpwAplus X := by
  rw [support] at hX ⊢
  have ht : ∑ t, ∑ p ∈ X t, wt p = 5 * kpwAlpha := by
    have hd : (↑(univ : Finset (Fin 5)) : Set (Fin 5)).PairwiseDisjoint X :=
      fun _ _ _ _ hne => hX.1 hne
    rw [← sum_biUnion hd, hX.2]
    decide +kernel
  apply rigid _ hX
  intro t
  rw [← units]
  have hsub : X t ⊆ cells.toFinset := by
    rw [← hX.2]
    exact subset_biUnion_of_mem X (mem_univ t)
  apply catalogue _ hsub
  by_contra hne
  have hbad := sum_lt_sum (s := univ) (f := fun _ : Fin 5 => kpwAlpha)
    (g := fun t => ∑ p ∈ X t, wt p) (fun t _ => h t)
    ⟨t, mem_univ t, lt_of_le_of_ne (h t) (Ne.symm hne)⟩
  simpa [ht] using hbad

theorem solution :
    kpwAplus.card = 19 ∧
    (∀ i, ∑ j, kpwA i j = kpwAlpha) ∧ (∀ j, ∑ i, kpwA i j = kpwAlpha) ∧
    (Nat.size kpwAlpha ≤ 751 ∧ ∀ i j, Nat.size (kpwA i j) ≤ 751) ∧
    (∀ X : Fin 5 → Finset (Fin 5 × Fin 5), IsPartitionOf kpwAplus X →
      (∀ t, kpwAlpha ≤ ∑ p ∈ X t, kpwA p.1 p.2) → IsRowOrColPartition kpwAplus X) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, fullPartition⟩
  decide +kernel
