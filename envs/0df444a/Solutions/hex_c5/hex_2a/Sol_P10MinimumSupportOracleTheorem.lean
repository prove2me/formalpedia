-- Prove2me | solution 1 for P10MinimumSupportOracleTheorem
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-16T23:27:30.872578+00:00
-- url     : https://prove2.me/submissions/44da105c-4cb1-4f5c-bd1f-7cd749e88066

import Definitions.hex_71.hex_dd.Def_P10MinimumSupport
import Theorems.hex_88.hex_f5.Thm_P10ZeroGreedyExtractionTheorem

@[expose] public section

open Finset
open P10MinimumSupport
open P10AnfMinWeight

private theorem scan_spec {n : ℕ} (A : SparseBDD.Support n) (ds : List ℕ) :
    (scanDegrees A ds).1 = ds.toFinset.filter
      (fun d => (P10ZeroGreedy.degreeCandidates A d univ).Nonempty) ∧
    (scanDegrees A ds).2 = ds.length := by
  induction ds with
  | nil => simp [scanDegrees]
  | cons d ds ih =>
      by_cases hp : (P10ZeroGreedy.degreeCandidates A d univ).Nonempty <;>
        simp [scanDegrees, ih.1, ih.2, hp, Finset.filter_insert]

private theorem candidate_of_mem {n : ℕ} (A : SparseBDD.Support n)
    (T : SparseBDD.Term n) (hT : T ∈ A) :
    (P10ZeroGreedy.degreeCandidates A T.card univ).Nonempty := by
  exact ⟨T, Finset.mem_filter.mpr ⟨hT, rfl, Finset.subset_univ T⟩⟩

private theorem min_term_eval_nonzero {n : ℕ} (A : SparseBDD.Support n)
    (S : SparseBDD.Term n) (hS : S ∈ A) (hmin : ∀ T ∈ A, S.card ≤ T.card) :
    anfEval A (indicator S) ≠ 0 := by
  unfold anfEval
  rw [Finset.sum_eq_single_of_mem S hS]
  · have hmono : monomialEval (indicator S) S = 1 := by
      unfold monomialEval
      apply Finset.prod_eq_one
      intro i hi
      simp [indicator, hi]
    rw [hmono]
    exact one_ne_zero
  · intro T hT hne
    have hnot : ¬ T ⊆ S := by
      intro hsub
      exact hne (Finset.eq_of_subset_of_card_le hsub (hmin T hT))
    obtain ⟨i, hiT, hiS⟩ := Finset.not_subset.mp hnot
    exact Finset.prod_eq_zero hiT (by simp [indicator, hiS])

private theorem min_term_weight_le {n : ℕ} (A : SparseBDD.Support n)
    (S : SparseBDD.Term n) (hmin : ∀ T ∈ A, S.card ≤ T.card)
    (y : SparseBDD.X n) (hy : anfEval A y ≠ 0) : S.card ≤ weight y := by
  by_contra hn
  have hlt : weight y < S.card := Nat.lt_of_not_ge hn
  apply hy
  unfold anfEval
  apply Finset.sum_eq_zero
  intro T hT
  have hnot : ¬ T ⊆ ones y := by
    intro hsub
    have hc := Finset.card_le_card hsub
    have hm := hmin T hT
    dsimp [weight] at hlt
    omega
  obtain ⟨i, hiT, hiNot⟩ := Finset.not_subset.mp hnot
  have hi : y i = false := by
    have hi' : y i ≠ true := by simpa [ones] using hiNot
    cases h : y i <;> simp_all
  unfold monomialEval
  exact Finset.prod_eq_zero hiT (by simp [hi])

/-- An exact-degree existence oracle yields a minimum-weight nonzero input;
the counter charges oracle calls only. -/
theorem solution {n : ℕ} (A : SparseBDD.Support n) (hA : A.Nonempty) :
    let r := minimumSupport A
    ∃ S, r.1 = some S ∧ S ∈ A ∧
      anfEval A (indicator S) ≠ 0 ∧ weight (indicator S) = S.card ∧
      (∀ y : SparseBDD.X n, anfEval A y ≠ 0 → S.card ≤ weight y) ∧
      r.2 = 2 * n + 1 := by
  let hits := scanDegrees A (List.range (n + 1))
  have hscan : hits.1 = (Finset.range (n + 1)).filter
      (fun d => (P10ZeroGreedy.degreeCandidates A d univ).Nonempty) := by
    change (scanDegrees A (List.range (n + 1))).1 = _
    rw [(scan_spec A (List.range (n + 1))).1]
    ext d
    simp
  have hcount : hits.2 = n + 1 := by
    simpa [hits] using (scan_spec A (List.range (n + 1))).2
  have hmem (T : SparseBDD.Term n) (hT : T ∈ A) : T.card ∈ hits.1 := by
    rw [hscan, Finset.mem_filter, Finset.mem_range]
    have hc : T.card ≤ n := by simpa using Finset.card_le_univ T
    exact ⟨Nat.lt_succ_of_le hc, candidate_of_mem A T hT⟩
  obtain ⟨T, hT⟩ := hA
  have hHits : hits.1.Nonempty := ⟨T.card, hmem T hT⟩
  let d := hits.1.min' hHits
  have hdMem : d ∈ hits.1 := Finset.min'_mem hits.1 hHits
  have hdCandidate : (P10ZeroGreedy.degreeCandidates A d univ).Nonempty := by
    rw [hscan, Finset.mem_filter] at hdMem
    exact hdMem.2
  let q := P10ZeroGreedy.zeroRunCount A d (List.finRange n) (univ, ∅)
  have hq : q.1.1 ∈ A ∧ q.1.1.card = d ∧ q.2 = n := by
    simpa [q] using P10ZeroGreedyExtractionTheorem A d hdCandidate
  have hmin : ∀ U ∈ A, q.1.1.card ≤ U.card := by
    intro U hU
    rw [hq.2.1]
    exact Finset.min'_le hits.1 U.card (hmem U hU)
  refine ⟨q.1.1, ?_, hq.1, min_term_eval_nonzero A q.1.1 hq.1 hmin, ?_, ?_, ?_⟩
  · simp only [minimumSupport]
    change (if h : hits.1.Nonempty then
      (some (P10ZeroGreedy.zeroRunCount A (hits.1.min' h) (List.finRange n)
        (univ, ∅)).1.1, hits.2 + (P10ZeroGreedy.zeroRunCount A (hits.1.min' h)
        (List.finRange n) (univ, ∅)).2) else (none, hits.2)).1 = some q.1.1
    rw [dif_pos hHits]
  · simp [weight, ones, indicator]
  · exact min_term_weight_le A q.1.1 hmin
  · simp only [minimumSupport]
    change (if h : hits.1.Nonempty then
      (some (P10ZeroGreedy.zeroRunCount A (hits.1.min' h) (List.finRange n)
        (univ, ∅)).1.1, hits.2 + (P10ZeroGreedy.zeroRunCount A (hits.1.min' h)
        (List.finRange n) (univ, ∅)).2) else (none, hits.2)).2 = 2 * n + 1
    rw [dif_pos hHits]
    change hits.2 + q.2 = 2 * n + 1
    rw [hcount, hq.2.2]
    omega

#print axioms solution
