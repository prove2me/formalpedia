-- Prove2me | solution 1 for FeldmanNissan2026.lemma_2_11
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T04:17:48.720182+00:00
-- url     : https://prove2.me/submissions/40749ab3-85de-49a1-be04-c8b8e09a0116

import Definitions.hex_b1.hex_bd.Def_FeldmanNissan2026_Defs
import Mathlib

namespace FNAux

open FeldmanNissan2026

/-- A criterion for lexicographic comparison of two sorted lists of the same length: below the
threshold `a` the two lists agree, and `L` has more entries `≤ a` than `L'`. -/
theorem lex_of_threshold (a : ℝ) : ∀ (L L' : List ℝ), L.Pairwise (· ≤ ·) → L'.Pairwise (· ≤ ·) →
    L.length = L'.length →
    (L.filter (fun x => decide (x < a))).Perm (L'.filter (fun x => decide (x < a))) →
    L'.countP (fun x => decide (x ≤ a)) < L.countP (fun x => decide (x ≤ a)) →
    List.Lex (· < ·) L L' := by
  intro L
  induction L with
  | nil =>
    intro L' _ _ _ _ hc
    simp at hc
  | cons x xs ih =>
    intro L' hL hL' hlen hperm hc
    cases L' with
    | nil => simp at hlen
    | cons y ys =>
      have hxs := List.pairwise_cons.1 hL
      have hys := List.pairwise_cons.1 hL'
      have hlen' : xs.length = ys.length := by simpa using hlen
      by_cases hxa : x < a
      · have hx_mem : x ∈ (y :: ys).filter (fun z => decide (z < a)) := by
          apply hperm.subset
          simp [hxa]
        have hx_mem' : x ∈ y :: ys := (List.mem_filter.1 hx_mem).1
        have hyx : y ≤ x := by
          rcases List.mem_cons.1 hx_mem' with h | h
          · rw [h]
          · exact hys.1 x h
        have hya : y < a := lt_of_le_of_lt hyx hxa
        have hy_mem : y ∈ (x :: xs).filter (fun z => decide (z < a)) := by
          apply hperm.symm.subset
          simp [hya]
        have hy_mem' : y ∈ x :: xs := (List.mem_filter.1 hy_mem).1
        have hxy : x ≤ y := by
          rcases List.mem_cons.1 hy_mem' with h | h
          · rw [h]
          · exact hxs.1 y h
        have hEq : x = y := le_antisymm hxy hyx
        subst hEq
        apply List.Lex.cons
        apply ih ys hxs.2 hys.2 hlen'
        · rw [List.filter_cons_of_pos (by simpa using hxa),
            List.filter_cons_of_pos (by simpa using hxa)] at hperm
          exact List.Perm.cons_inv hperm
        · have hxa' : x ≤ a := hxa.le
          rw [List.countP_cons_of_pos (by simpa using hxa'),
            List.countP_cons_of_pos (by simpa using hxa')] at hc
          omega
      · have hax : a ≤ x := not_lt.1 hxa
        have hfil : (x :: xs).filter (fun z => decide (z < a)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro z hz
          have hxz : x ≤ z := by
            rcases List.mem_cons.1 hz with h | h
            · rw [h]
            · exact hxs.1 z h
          have : ¬ z < a := not_lt.2 (le_trans hax hxz)
          simpa using this
        rw [hfil] at hperm
        have hfil' : (y :: ys).filter (fun z => decide (z < a)) = [] :=
          List.Perm.eq_nil hperm.symm
        have hay : a ≤ y := by
          by_contra h
          have hmem : y ∈ (y :: ys).filter (fun z => decide (z < a)) := by
            simp [not_le.1 h]
          rw [hfil'] at hmem
          simp at hmem
        have hpos : 0 < (x :: xs).countP (fun z => decide (z ≤ a)) := by omega
        obtain ⟨e, he, hea⟩ := List.countP_pos_iff.1 hpos
        have hxe : x ≤ e := by
          rcases List.mem_cons.1 he with h | h
          · rw [h]
          · exact hxs.1 e h
        have hea' : e ≤ a := by simpa using hea
        have hxa2 : x = a := le_antisymm (le_trans hxe hea') hax
        by_cases hlt : a < y
        · apply List.Lex.rel
          rw [hxa2]
          exact hlt
        · have hya : y = a := le_antisymm (not_lt.1 hlt) hay
          rw [hya, hxa2]
          apply List.Lex.cons
          apply ih ys hxs.2 hys.2 hlen'
          · have e1 : (x :: xs).filter (fun z => decide (z < a)) =
                xs.filter (fun z => decide (z < a)) :=
              List.filter_cons_of_neg (by simpa using hxa)
            have e2 : (y :: ys).filter (fun z => decide (z < a)) =
                ys.filter (fun z => decide (z < a)) :=
              List.filter_cons_of_neg (by simp [hya])
            rw [← e1, ← e2, hfil, hfil']
          · rw [List.countP_cons_of_pos (by simpa using hya.le),
              List.countP_cons_of_pos (by simpa using hxa2.le)] at hc
            omega

variable {m k : ℕ}

theorem mem_part {S : Finset (Fin m)} {Y : Fin m → Fin k} {j : Fin k} {g : Fin m} :
    g ∈ part S Y j ↔ g ∈ S ∧ Y g = j := by
  unfold part
  exact Finset.mem_filter

theorem sorted_pairwise (f : Fin k → ℝ) :
    ((List.ofFn f).mergeSort fun a b => decide (a ≤ b)).Pairwise (· ≤ ·) := by
  have h := List.pairwise_mergeSort (le := fun a b : ℝ => decide (a ≤ b))
    (fun a b c hab hbc => by
      simp only [decide_eq_true_eq] at hab hbc ⊢
      exact le_trans hab hbc)
    (fun a b => by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact le_total a b) (List.ofFn f)
  exact h.imp (fun hab => by simpa using hab)

theorem sorted_perm (f : Fin k → ℝ) :
    ((List.ofFn f).mergeSort fun a b => decide (a ≤ b)).Perm (List.ofFn f) :=
  List.mergeSort_perm _ _

theorem sorted_length (f : Fin k → ℝ) :
    ((List.ofFn f).mergeSort fun a b => decide (a ≤ b)).length = k := by
  rw [List.length_mergeSort, List.length_ofFn]

/-- The threshold criterion, for sorted lists coming from two functions on `Fin k`. -/
theorem lex_sorted (f f' : Fin k → ℝ) (a : ℝ)
    (h1 : ∀ l, f l < a ↔ f' l < a) (h2 : ∀ l, f l < a → f l = f' l)
    (h3 : ∀ l, f' l ≤ a → f l ≤ a) (i : Fin k) (h4 : f i ≤ a) (h5 : ¬ f' i ≤ a) :
    List.Lex (· < ·) ((List.ofFn f).mergeSort fun a b => decide (a ≤ b))
      ((List.ofFn f').mergeSort fun a b => decide (a ≤ b)) := by
  apply lex_of_threshold a _ _ (sorted_pairwise f) (sorted_pairwise f')
  · rw [sorted_length, sorted_length]
  · refine ((sorted_perm f).filter _).trans (List.Perm.trans ?_ ((sorted_perm f').filter _).symm)
    rw [List.ofFn_eq_map, List.ofFn_eq_map, List.filter_map, List.filter_map]
    have e1 : (List.finRange k).filter ((fun x => decide (x < a)) ∘ f) =
        (List.finRange k).filter ((fun x => decide (x < a)) ∘ f') := by
      apply List.filter_congr
      intro l _
      simp only [Function.comp]
      rw [decide_eq_decide]
      exact h1 l
    rw [← e1]
    apply List.Perm.of_eq
    apply List.map_congr_left
    intro l hl
    have := (List.mem_filter.1 hl).2
    simp only [Function.comp, decide_eq_true_eq] at this
    exact h2 l this
  · rw [(sorted_perm f).countP_eq, (sorted_perm f').countP_eq, List.ofFn_eq_map, List.ofFn_eq_map,
      List.countP_map, List.countP_map]
    have hi : i ∈ List.finRange k := List.mem_finRange i
    have hp := List.perm_cons_erase hi
    rw [hp.countP_eq, hp.countP_eq, List.countP_cons_of_neg (by simpa using h5),
      List.countP_cons_of_pos (by simpa using h4)]
    have hle : ((List.finRange k).erase i).countP ((fun x => decide (x ≤ a)) ∘ f') ≤
        ((List.finRange k).erase i).countP ((fun x => decide (x ≤ a)) ∘ f) := by
      apply List.countP_mono_left
      intro l _ hl
      simp only [Function.comp, decide_eq_true_eq] at hl ⊢
      exact h3 l hl
    omega

end FNAux

open FeldmanNissan2026

theorem solution {m k : ℕ} (hk : 1 ≤ k) (v : Fin m → ℝ) (S : Finset (Fin m))
    (Y : Fin m → Fin k) (hY : IsLeximin v S k Y) :
    (⨅ j, val v (part S Y j)) = muK v k S ∧
      ∀ i j, i ≠ j → mu2 v (part S Y i ∪ part S Y j) ≤ val v (part S Y i) := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  constructor
  · unfold muK
    apply le_antisymm
    · exact le_ciSup (f := fun Y' : Fin m → Fin k => ⨅ j, val v (part S Y' j))
        (Set.finite_range _).bddAbove Y
    · apply ciSup_le
      intro Y'
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨j0, hj0⟩ := exists_eq_ciInf_of_finite (f := fun j => val v (part S Y j))
      apply hY Y'
      unfold sortedVals
      apply FNAux.lex_sorted _ _ (⨅ j, val v (part S Y j)) _ _ _ j0 (le_of_eq hj0)
      · have : (⨅ j, val v (part S Y' j)) ≤ val v (part S Y' j0) :=
          ciInf_le (Set.finite_range _).bddBelow j0
        intro h
        linarith
      · intro l
        have h1 : (⨅ j, val v (part S Y j)) ≤ val v (part S Y l) :=
          ciInf_le (Set.finite_range _).bddBelow l
        have h2 : (⨅ j, val v (part S Y' j)) ≤ val v (part S Y' l) :=
          ciInf_le (Set.finite_range _).bddBelow l
        constructor
        · intro h; linarith
        · intro h; linarith
      · intro l h
        have h1 : (⨅ j, val v (part S Y j)) ≤ val v (part S Y l) :=
          ciInf_le (Set.finite_range _).bddBelow l
        linarith
      · intro l h
        have h2 : (⨅ j, val v (part S Y' j)) ≤ val v (part S Y' l) :=
          ciInf_le (Set.finite_range _).bddBelow l
        linarith
  · intro i j hij
    by_contra hlt
    rw [not_le] at hlt
    unfold mu2 at hlt
    rw [Finset.lt_sup'_iff] at hlt
    obtain ⟨C, hCp, hC⟩ := hlt
    have hCsub := Finset.mem_powerset.1 hCp
    rw [lt_min_iff] at hC
    -- the two parts are disjoint subsets of `S`
    have hdisj : Disjoint (part S Y i) (part S Y j) := by
      rw [Finset.disjoint_left]
      intro g hg1 hg2
      simp only [part, Finset.mem_filter] at hg1 hg2
      exact hij (hg1.2.symm.trans hg2.2)
    have hsum : val v C + val v ((part S Y i ∪ part S Y j) \ C) =
        val v (part S Y i) + val v (part S Y j) := by
      unfold val
      rw [add_comm, Finset.sum_sdiff hCsub, Finset.sum_union hdisj]
    -- the modified partition
    classical
    obtain ⟨Y', hY'⟩ : ∃ Y' : Fin m → Fin k, ∀ g, Y' g =
        if g ∈ C then i else if g ∈ part S Y i ∪ part S Y j then j else Y g :=
      ⟨fun g => if g ∈ C then i else if g ∈ part S Y i ∪ part S Y j then j else Y g,
        fun g => rfl⟩
    have hSi : ∀ g, g ∈ part S Y i ∪ part S Y j → g ∈ S := by
      intro g hg
      rcases Finset.mem_union.1 hg with h | h
      · exact (Finset.mem_filter.1 h).1
      · exact (Finset.mem_filter.1 h).1
    have hpi : part S Y' i = C := by
      ext g
      rw [FNAux.mem_part, hY' g]
      constructor
      · rintro ⟨hgS, hg⟩
        by_contra hgC
        rw [if_neg hgC] at hg
        by_cases hgU : g ∈ part S Y i ∪ part S Y j
        · rw [if_pos hgU] at hg
          exact hij hg.symm
        · rw [if_neg hgU] at hg
          exact hgU (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hgS, hg⟩))
      · intro hgC
        exact ⟨hSi g (hCsub hgC), by rw [if_pos hgC]⟩
    have hpj : part S Y' j = (part S Y i ∪ part S Y j) \ C := by
      ext g
      rw [FNAux.mem_part, hY' g, Finset.mem_sdiff]
      constructor
      · rintro ⟨hgS, hg⟩
        by_cases hgC : g ∈ C
        · rw [if_pos hgC] at hg
          exact absurd hg hij
        · rw [if_neg hgC] at hg
          by_cases hgU : g ∈ part S Y i ∪ part S Y j
          · exact ⟨hgU, hgC⟩
          · rw [if_neg hgU] at hg
            exact absurd (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hgS, hg⟩)) hgU
      · rintro ⟨hgU, hgC⟩
        exact ⟨hSi g hgU, by rw [if_neg hgC, if_pos hgU]⟩
    have hpl : ∀ l, l ≠ i → l ≠ j → part S Y' l = part S Y l := by
      intro l hli hlj
      ext g
      rw [FNAux.mem_part, FNAux.mem_part, hY' g]
      constructor
      · rintro ⟨hgS, hg⟩
        by_cases hgC : g ∈ C
        · rw [if_pos hgC] at hg
          exact absurd hg.symm hli
        · rw [if_neg hgC] at hg
          by_cases hgU : g ∈ part S Y i ∪ part S Y j
          · rw [if_pos hgU] at hg
            exact absurd hg.symm hlj
          · rw [if_neg hgU] at hg
            exact ⟨hgS, hg⟩
      · rintro ⟨hgS, hg⟩
        have hgU : g ∉ part S Y i ∪ part S Y j := by
          intro hgU
          rcases Finset.mem_union.1 hgU with h | h
          · exact hli (hg.symm.trans (Finset.mem_filter.1 h).2)
          · exact hlj (hg.symm.trans (Finset.mem_filter.1 h).2)
        have hgC : g ∉ C := fun h => hgU (hCsub h)
        exact ⟨hgS, by rw [if_neg hgC, if_neg hgU]; exact hg⟩
    apply hY Y'
    unfold sortedVals
    have hb : val v (part S Y i) < val v (part S Y j) := by linarith [hC.1, hC.2]
    have hnew : ∀ l, val v (part S Y' l) =
        if l = i then val v C else if l = j then val v ((part S Y i ∪ part S Y j) \ C)
        else val v (part S Y l) := by
      intro l
      by_cases hli : l = i
      · rw [if_pos hli, hli, hpi]
      · by_cases hlj : l = j
        · rw [if_neg hli, if_pos hlj, hlj, hpj]
        · rw [if_neg hli, if_neg hlj, hpl l hli hlj]
    apply FNAux.lex_sorted _ _ (val v (part S Y i)) _ _ _ i le_rfl
    · rw [hnew i, if_pos rfl]
      exact not_le.2 hC.1
    · intro l
      rw [hnew l]
      by_cases hli : l = i
      · rw [if_pos hli, hli]
        constructor
        · intro h; exact absurd h (lt_irrefl _)
        · intro h; linarith [hC.1]
      · by_cases hlj : l = j
        · rw [if_neg hli, if_pos hlj, hlj]
          constructor
          · intro h; linarith
          · intro h; linarith [hC.2]
        · rw [if_neg hli, if_neg hlj]
    · intro l h
      rw [hnew l]
      by_cases hli : l = i
      · rw [hli] at h; exact absurd h (lt_irrefl _)
      · by_cases hlj : l = j
        · rw [hlj] at h; linarith
        · rw [if_neg hli, if_neg hlj]
    · intro l h
      rw [hnew l] at h
      by_cases hli : l = i
      · rw [hli]
      · by_cases hlj : l = j
        · rw [if_neg hli, if_pos hlj] at h; linarith [hC.2]
        · rw [if_neg hli, if_neg hlj] at h; exact h
