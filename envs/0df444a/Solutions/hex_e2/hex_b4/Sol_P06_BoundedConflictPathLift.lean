-- Prove2me | solution 1 for P06_BoundedConflictPathLift
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T22:28:31.166509+00:00
-- url     : https://prove2.me/submissions/c1e7da09-39ee-41f9-8adf-d2a185437d7d

import Definitions.hex_70.hex_13.Def_P06_BoundedConflictPathModel
import Theorems.hex_82.hex_0e.Thm_P06_ConflictSelectorHierarchy

namespace ConflictPath
open MvPolynomial ConflictSelector

variable {ι J : Type} (F : J → Poly ι)

lemma weightDegree (p : Path ι) : (weight p).totalDegree ≤ p.length := by
  induction p with
  | nil => simp [weight]
  | cons q p ih =>
    have hf : (factor q).totalDegree ≤ 1 := by
      unfold factor
      split
      · simp
      · exact (totalDegree_sub _ _).trans (by simp)
    change (factor q * weight p).totalDegree ≤ p.length + 1
    exact (totalDegree_mul _ _).trans (by omega)

variable [Fintype ι] [DecidableEq ι]

lemma conflict (p : Path ι) (i : ι) :
    i ∈ active (flags p) ↔ (i, true) ∈ p ∧ (i, false) ∈ p := by
  simp [active, flags]

lemma replacement (p : Path ι) (i : ι) (hi : i ∈ active (flags p)) :
    (residual p i).length = p.length - 2 ∧
    (weight (residual p i)).totalDegree ≤ p.length - 2 ∧ Lifts F p (replacePair J p i) := by
  obtain ⟨ht, hf⟩ := (conflict p i).mp hi
  have hf' : (i, false) ∈ p.erase (i, true) := (List.mem_erase_of_ne (by simp)).mpr hf
  have len : (residual p i).length = p.length - 2 := by
    rw [residual, List.length_erase_of_mem hf', List.length_erase_of_mem ht]
    omega
  refine ⟨len, len ▸ weightDegree (residual p i), by simp [replacePair], ?_⟩
  have pair : -(X i ^ 2 - X i : Poly ι) = factor (i, true) * factor (i, false) := by
    simp [factor, pow_two, mul_sub]
  rw [replacePair, map_mul, map_neg, eval_X, eval_C, native, pair, mul_assoc]
  have perm := (List.perm_cons_erase ht).trans
    ((List.perm_cons_erase hf').cons (i, true))
  exact (perm.map factor).prod_eq.symm

lemma termValue (p : Path ι) (T : Finset ι) (hne : T.Nonempty) :
    (term J p T).totalDegree ≤ 1 ∧ eval 0 (term J p T) = 0 ∧
    eval (native F) (term J p T) = C (∏ i ∈ T, flags p i) * weight p := by
  rw [term, dif_pos hne]
  by_cases hs : T ⊆ active (flags p)
  · have hv := (replacement F p _ (hs (Classical.choose_spec hne))).2.2
    have hprod : (∏ i ∈ T, flags p i) = 1 := by
      exact Finset.prod_eq_one fun i hi => if_pos ((conflict p i).mp (hs hi))
    rw [if_pos hs, hprod, map_one, one_mul]
    refine ⟨?_, hv⟩
    unfold replacePair
    exact (totalDegree_mul _ _).trans (by simp)
  · obtain ⟨i, hi, hn⟩ := Finset.not_subset.mp hs
    have hzero : flags p i = 0 := if_neg (mt (conflict p i).mpr hn)
    rw [if_neg hs, Finset.prod_eq_zero hi hzero]
    simp

lemma badValue (d : ℕ) (p : Path ι) :
    (bad J d p).totalDegree ≤ 1 ∧ eval 0 (bad J d p) = 0 ∧
    eval (native F) (bad J d p) = C (eval (flags p) (selector ι d)) * weight p ∧
    (Bounded d p → Lifts F p (bad J d p)) := by
  let ts := (Finset.univ : Finset ι).powerset.filter (fun T => 1 ≤ T.card ∧ T.card ≤ d)
  have hne : ∀ T ∈ ts, T.Nonempty := fun _ ht => Finset.card_pos.mp (Finset.mem_filter.mp ht).2.1
  have hz : eval 0 (bad J d p) = 0 := by
    rw [bad, map_sum]
    exact Finset.sum_eq_zero fun T ht => (termValue F p T (hne T ht)).2.1
  have hn : eval (native F) (bad J d p) = C (eval (flags p) (selector ι d)) * weight p := by
    rw [bad, selector, map_sum, map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun T ht => ?_
    simpa only [map_prod, eval_X] using (termValue F p T (hne T ht)).2.2
  refine ⟨totalDegree_finsetSum_le fun T ht => (termValue F p T (hne T ht)).1, hz, hn, ?_⟩
  intro h
  have he := (P06_ConflictSelectorHierarchy ι d).1.2.2.2 (flags p) h.2
  have hp := Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp h.1)
  refine ⟨hz, ?_⟩
  rw [hn, he, bit, if_neg hp, map_one, one_mul]

lemma aggregate {P : Type} [Fintype P] (d : ℕ) (paths : P → Path ι)
    (given : P → Option (Cert ι J)) (partition : (∑ k, weight (paths k)) = 1)
    (valid : ∀ k, Valid F d (paths k) (given k)) :
    eval 0 (assemble d paths given) = 0 ∧ eval (native F) (assemble d paths given) = 1 := by
  have each : ∀ k, Lifts F (paths k) ((given k).getD (bad J d (paths k))) := by
    intro k
    have hk := valid k
    cases h : given k with
    | some A => rw [h] at hk; exact hk
    | none => rw [h] at hk; exact (badValue F d _).2.2.2 hk
  unfold assemble
  rw [map_sum, map_sum]
  exact ⟨Finset.sum_eq_zero fun k _ => (each k).1,
    (Finset.sum_congr rfl fun k _ => (each k).2).trans partition⟩

end ConflictPath

open ConflictPath

theorem solution : ConflictPath.Statement := by
  intro ι J _ _ F d
  refine ⟨replacement F, badValue F d, ?_, fun paths given => aggregate F d paths given⟩
  intro p j r h
  simp [Lifts, clause, native, h]
