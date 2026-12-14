-- Prove2me | solution 1 for SimpleOmega94.cauchy_cluster_fusion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T10:58:09.231718+00:00
-- url     : https://prove2.me/submissions/8286e81f-ed6f-4fc3-ad31-0d5add65dfd8

import Definitions.hex_0c.hex_9c.Def_SimpleOmega94_CauchyPairing
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false

noncomputable section

open BigOperators
open scoped Classical

namespace SimpleOmega94.CauchyClusterFusion

/-! ## Section 1: Sublists of indexed tuples and shuffle inversion counts -/

/-- Ordered sublist of `v : Fin n → α` at indices in `S : Finset (Fin n)`. -/
private def sublistVec {α : Type} {n : ℕ} (v : Fin n → α) (S : Finset (Fin n)) : List α :=
  ((List.finRange n).filter (fun i => decide (i ∈ S))).map v

/-- Shuffle inversion count: pairs `(a ∈ S, b ∉ S)` with `b < a`. -/
private def subsetInv {n : ℕ} (S : Finset (Fin n)) : ℕ :=
  ∑ a ∈ S, (Sᶜ.filter (fun b => b < a)).card

/-- Restriction of `S : Finset (Fin (n + 1))` to `Fin n` via `Fin.succ`. -/
private def tailSet {n : ℕ} (S : Finset (Fin (n + 1))) : Finset (Fin n) :=
  S.preimage Fin.succ (Fin.succ_injective n).injOn

/-- Restriction of `S : Finset (Fin (n + 1))` to `Fin n` via `j.succAbove`. -/
private def eraseSet {n : ℕ} (S : Finset (Fin (n + 1))) (j : Fin (n + 1)) : Finset (Fin n) :=
  S.preimage j.succAbove (Fin.succAbove_right_injective).injOn

private lemma mem_tailSet {n : ℕ} {S : Finset (Fin (n + 1))} {i : Fin n} :
    i ∈ tailSet S ↔ i.succ ∈ S :=
  Finset.mem_preimage

private lemma mem_eraseSet {n : ℕ} {S : Finset (Fin (n + 1))} {j : Fin (n + 1)} {i : Fin n} :
    i ∈ eraseSet S j ↔ j.succAbove i ∈ S :=
  Finset.mem_preimage

private lemma tailSet_compl {n : ℕ} (S : Finset (Fin (n + 1))) :
    tailSet Sᶜ = (tailSet S)ᶜ := by
  ext i; simp [mem_tailSet]

private lemma eraseSet_compl {n : ℕ} (S : Finset (Fin (n + 1))) (j : Fin (n + 1)) :
    eraseSet Sᶜ j = (eraseSet S j)ᶜ := by
  ext i; simp [mem_eraseSet]

private lemma sublistVec_zero {α : Type} (v : Fin 0 → α) (S : Finset (Fin 0)) :
    sublistVec v S = [] := rfl

private lemma sublistVec_univ {α : Type} {n : ℕ} (v : Fin n → α) :
    sublistVec v Finset.univ = List.ofFn v := by
  unfold sublistVec
  have hf : (List.finRange n).filter (fun i => decide (i ∈ (Finset.univ : Finset (Fin n)))) =
      List.finRange n := by
    simp
  rw [hf, List.ofFn_eq_map]

private lemma sublistVec_empty {α : Type} {n : ℕ} (v : Fin n → α) :
    sublistVec v ∅ = [] := by
  simp [sublistVec]

private lemma sublistVec_succ {α : Type} {n : ℕ} (v : Fin (n + 1) → α)
    (S : Finset (Fin (n + 1))) :
    sublistVec v S =
      if (0 : Fin (n + 1)) ∈ S then v 0 :: sublistVec (v ∘ Fin.succ) (tailSet S)
      else sublistVec (v ∘ Fin.succ) (tailSet S) := by
  unfold sublistVec
  rw [List.finRange_succ]
  simp only [List.filter_cons, decide_eq_true_eq]
  have hfn : ((fun i : Fin (n + 1) => decide (i ∈ S)) ∘ Fin.succ) =
      (fun i : Fin n => decide (i ∈ tailSet S)) := by
    funext i; simp [mem_tailSet]
  split_ifs with h0
  · simp only [List.map_cons]
    congr 1
    rw [List.filter_map, List.map_map, hfn]
  · rw [List.filter_map, List.map_map, hfn]

private lemma card_tailSet {n : ℕ} (S : Finset (Fin (n + 1))) :
    S.card = (if (0 : Fin (n + 1)) ∈ S then 1 else 0) + (tailSet S).card := by
  have himg : S.erase 0 = (tailSet S).image Fin.succ := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_image, mem_tailSet]
    constructor
    · rintro ⟨hx0, hxS⟩
      exact ⟨x.pred hx0, by simpa [Fin.succ_pred] using hxS, Fin.succ_pred x hx0⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨Fin.succ_ne_zero i, hi⟩
  have h1 : (S.erase 0).card = (tailSet S).card := by
    rw [himg, Finset.card_image_of_injective _ (Fin.succ_injective _)]
  by_cases h0 : (0 : Fin (n + 1)) ∈ S
  · rw [if_pos h0, ← h1]
    have := Finset.card_erase_add_one h0
    omega
  · rw [if_neg h0, zero_add, ← h1, Finset.erase_eq_of_notMem h0]

private lemma sublistVec_length {α : Type} {n : ℕ} (v : Fin n → α) (S : Finset (Fin n)) :
    (sublistVec v S).length = S.card := by
  induction n with
  | zero =>
    have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
    subst hS; rfl
  | succ n ih =>
    rw [sublistVec_succ, card_tailSet]
    split_ifs with h0
    · simp only [List.length_cons, ih]; omega
    · simp only [ih, zero_add]

private lemma sublistVec_mem {α : Type} {n : ℕ} {v : Fin n → α} {S : Finset (Fin n)} {x : α}
    (hx : x ∈ sublistVec v S) : ∃ i ∈ S, v i = x := by
  unfold sublistVec at hx
  rw [List.mem_map] at hx
  rcases hx with ⟨i, hi, rfl⟩
  rw [List.mem_filter] at hi
  exact ⟨i, by simpa using hi.2, rfl⟩

private lemma list_ofFn_eraseIdx {α : Type} {n : ℕ} (v : Fin (n + 1) → α) (j : Fin (n + 1)) :
    (List.ofFn v).eraseIdx j.1 = List.ofFn (v ∘ j.succAbove) := by
  apply List.ext_getElem
  · simp [List.length_eraseIdx, j.2]
  · intro i hi1 hi2
    rw [List.getElem_eraseIdx]
    simp only [List.getElem_ofFn, Function.comp_apply, Fin.succAbove]
    by_cases hlt : i < j.1
    · have hlt' : (⟨i, by simpa using hi2⟩ : Fin n).castSucc < j := Fin.mk_lt_mk.mpr hlt
      rw [dif_pos hlt, if_pos hlt']; rfl
    · have hlt' : ¬ (⟨i, by simpa using hi2⟩ : Fin n).castSucc < j := fun h => hlt (Fin.mk_lt_mk.mp h)
      rw [dif_neg hlt, if_neg hlt']; rfl

private lemma succAbove_succ_succ {n : ℕ} (j : Fin (n + 1)) (i : Fin n) :
    j.succ.succAbove i.succ = (j.succAbove i).succ := by
  apply Fin.ext
  simp only [Fin.succAbove, Fin.val_succ]
  split_ifs with h1 h2 h2
  · simp
  · exfalso; exact h2 (Fin.succ_lt_succ_iff.mp h1)
  · exfalso; exact h1 (Fin.succ_lt_succ_iff.mpr h2)
  · simp

private lemma sublistVec_eraseSet_notMem {α : Type} {n : ℕ} (v : Fin (n + 1) → α)
    (S : Finset (Fin (n + 1))) (j : Fin (n + 1)) (hj : j ∉ S) :
    sublistVec (v ∘ j.succAbove) (eraseSet S j) = sublistVec v S := by
  induction n with
  | zero =>
    have hj0 : j = 0 := Fin.ext (by omega)
    subst hj0
    have hS : S = ∅ := by
      ext x
      have hx : x = 0 := Fin.ext (by omega)
      subst hx; simp [hj]
    subst hS
    simp [sublistVec_zero, sublistVec_empty]
  | succ n ih =>
    revert hj
    refine Fin.cases ?_ ?_ j
    · intro hj0
      rw [sublistVec_succ v S, if_neg hj0]
      have h1 : (0 : Fin (n + 2)).succAbove = Fin.succ := by
        ext i; simp
      have h2 : eraseSet S 0 = tailSet S := by
        ext i; simp [mem_eraseSet, mem_tailSet]
      rw [h1, h2]
    · intro j' hj'
      rw [sublistVec_succ (v ∘ j'.succ.succAbove) (eraseSet S j'.succ), sublistVec_succ v S]
      have h0eq : j'.succ.succAbove 0 = 0 := Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero j')
      have h0mem : (0 : Fin (n + 1)) ∈ eraseSet S j'.succ ↔ (0 : Fin (n + 2)) ∈ S := by
        simp [mem_eraseSet, h0eq]
      have hcomp : (v ∘ j'.succ.succAbove) ∘ Fin.succ = (v ∘ Fin.succ) ∘ j'.succAbove := by
        ext i; simp [Function.comp]
      have hset : tailSet (eraseSet S j'.succ) = eraseSet (tailSet S) j' := by
        ext i; simp [mem_tailSet, mem_eraseSet]
      have hj't : j' ∉ tailSet S := by simpa [mem_tailSet] using hj'
      rw [hcomp, hset, ih (v ∘ Fin.succ) (tailSet S) j' hj't]
      by_cases h0 : (0 : Fin (n + 2)) ∈ S
      · rw [if_pos (h0mem.mpr h0), if_pos h0]; simp [Function.comp, h0eq]
      · rw [if_neg (fun h => h0 (h0mem.mp h)), if_neg h0]

private lemma rank_succ {n : ℕ} (S : Finset (Fin (n + 1))) (j : Fin n) :
    (S.filter (· < j.succ)).card =
      (if (0 : Fin (n + 1)) ∈ S then 1 else 0) + ((tailSet S).filter (· < j)).card := by
  have h1 : (S.filter (· < j.succ)).erase 0 = ((tailSet S).filter (· < j)).image Fin.succ := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_image, mem_tailSet]
    constructor
    · rintro ⟨hx0, hxS, hxlt⟩
      refine ⟨x.pred hx0, ⟨by simpa [Fin.succ_pred] using hxS, ?_⟩, Fin.succ_pred x hx0⟩
      rw [← Fin.succ_lt_succ_iff, Fin.succ_pred]; exact hxlt
    · rintro ⟨i, ⟨hiS, hilt⟩, rfl⟩
      exact ⟨Fin.succ_ne_zero i, hiS, Fin.succ_lt_succ_iff.mpr hilt⟩
  have hcard : ((S.filter (· < j.succ)).erase 0).card = ((tailSet S).filter (· < j)).card := by
    rw [h1, Finset.card_image_of_injective _ (Fin.succ_injective _)]
  by_cases h0 : (0 : Fin (n + 1)) ∈ S
  · have h0f : (0 : Fin (n + 1)) ∈ S.filter (· < j.succ) := by
      simp [h0, Fin.succ_pos]
    rw [if_pos h0, ← hcard]
    have := Finset.card_erase_add_one h0f
    omega
  · have h0f : (0 : Fin (n + 1)) ∉ S.filter (· < j.succ) := by simp [h0]
    rw [if_neg h0, zero_add, ← hcard, Finset.erase_eq_of_notMem h0f]

private lemma sublistVec_eraseSet_mem {α : Type} {n : ℕ} (v : Fin (n + 1) → α)
    (S : Finset (Fin (n + 1))) (j : Fin (n + 1)) (hj : j ∈ S) :
    sublistVec (v ∘ j.succAbove) (eraseSet S j) =
      (sublistVec v S).eraseIdx (S.filter (· < j)).card ∧
    (sublistVec v S)[(S.filter (· < j)).card]'(by
      rw [sublistVec_length]
      exact Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨j, hj, lt_irrefl j⟩)) =
      v j := by
  induction n with
  | zero =>
    have hj0 : j = 0 := Fin.ext (by omega)
    subst hj0
    have hS : S = Finset.univ := by
      ext x
      have hx : x = 0 := Fin.ext (by omega)
      subst hx; simp [hj]
    subst hS
    have hsub : sublistVec v Finset.univ = [v 0] := by
      rw [sublistVec_univ, List.ofFn_succ, List.ofFn_zero]
    constructor
    · rw [hsub]; simp [sublistVec_zero]
    · simp only [hsub]; simp
  | succ n ih =>
    revert hj
    refine Fin.cases ?_ ?_ j
    · intro h0
      have hf : (S.filter (· < (0 : Fin (n + 2)))).card = 0 := by simp
      have h1 : (0 : Fin (n + 2)).succAbove = Fin.succ := by
        ext i; simp
      have h2 : eraseSet S 0 = tailSet S := by
        ext i; simp [mem_eraseSet, mem_tailSet]
      constructor
      · rw [sublistVec_succ v S, if_pos h0, hf, List.eraseIdx_zero, List.tail_cons, h1, h2]
      · simp [sublistVec_succ v S, if_pos h0]
    · intro j' hj'
      have hj't : j' ∈ tailSet S := by simpa [mem_tailSet] using hj'
      have hih := ih (v ∘ Fin.succ) (tailSet S) j' hj't
      have h0eq : j'.succ.succAbove 0 = 0 := Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero j')
      have h0mem : (0 : Fin (n + 1)) ∈ eraseSet S j'.succ ↔ (0 : Fin (n + 2)) ∈ S := by
        simp [mem_eraseSet, h0eq]
      have hcomp : (v ∘ j'.succ.succAbove) ∘ Fin.succ = (v ∘ Fin.succ) ∘ j'.succAbove := by
        ext i; simp [Function.comp]
      have hset : tailSet (eraseSet S j'.succ) = eraseSet (tailSet S) j' := by
        ext i; simp [mem_tailSet, mem_eraseSet]
      by_cases h0 : (0 : Fin (n + 2)) ∈ S
      · constructor
        · rw [sublistVec_succ (v ∘ j'.succ.succAbove) (eraseSet S j'.succ),
            if_pos (h0mem.mpr h0), sublistVec_succ v S, if_pos h0, rank_succ, if_pos h0,
            add_comm 1, List.eraseIdx_cons_succ, hcomp, hset, hih.1]
          simp [Function.comp, h0eq]
        · simp only [sublistVec_succ v S, if_pos h0, rank_succ, add_comm 1,
            List.getElem_cons_succ]
          exact hih.2
      · constructor
        · rw [sublistVec_succ (v ∘ j'.succ.succAbove) (eraseSet S j'.succ),
            if_neg (fun h => h0 (h0mem.mp h)), sublistVec_succ v S, if_neg h0,
            rank_succ, if_neg h0, zero_add, hcomp, hset, hih.1]
        · simp only [sublistVec_succ v S, if_neg h0, rank_succ, zero_add]
          exact hih.2

/-! ### `subsetInv` recurrence identities -/

private lemma subsetInv_succ {n : ℕ} (S : Finset (Fin (n + 1))) :
    subsetInv S =
      (if (0 : Fin (n + 1)) ∈ S then 0 else (tailSet S).card) + subsetInv (tailSet S) := by
  unfold subsetInv
  have hsum : ∑ a ∈ S.erase 0, (Sᶜ.filter (· < a)).card =
      (if (0 : Fin (n + 1)) ∈ S then 0 else (tailSet S).card) +
        ∑ i ∈ tailSet S, ((tailSet S)ᶜ.filter (· < i)).card := by
    have himg : S.erase 0 = (tailSet S).image Fin.succ := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_image, mem_tailSet]
      constructor
      · rintro ⟨hx0, hxS⟩
        exact ⟨x.pred hx0, by simpa [Fin.succ_pred] using hxS, Fin.succ_pred x hx0⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨Fin.succ_ne_zero i, hi⟩
    rw [himg, Finset.sum_image (fun _ _ _ _ h => Fin.succ_injective _ h)]
    have hterm : ∀ i ∈ tailSet S,
        (Sᶜ.filter (· < i.succ)).card =
          (if (0 : Fin (n + 1)) ∈ S then 0 else 1) + ((tailSet S)ᶜ.filter (· < i)).card := by
      intro i _
      have h := rank_succ Sᶜ i
      rw [tailSet_compl] at h
      by_cases h0 : (0 : Fin (n + 1)) ∈ S
      · simp [h0] at h ⊢; exact h
      · simp [h0] at h ⊢; exact h
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    split_ifs <;> simp
  by_cases h0 : (0 : Fin (n + 1)) ∈ S
  · rw [← Finset.add_sum_erase S _ h0]
    have hzero : (Sᶜ.filter (· < (0 : Fin (n + 1)))).card = 0 := by simp
    rw [hzero, zero_add, hsum]
  · have her : S.erase 0 = S := Finset.erase_eq_of_notMem h0
    simpa [her] using hsum

private lemma card_lt_add_compl {n : ℕ} (S : Finset (Fin n)) (j : Fin n) :
    (S.filter (· < j)).card + (Sᶜ.filter (· < j)).card = j.1 := by
  have hdisj : Disjoint (S.filter (· < j)) (Sᶜ.filter (· < j)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.mem_compl.mp (Finset.mem_filter.mp h2).1) (Finset.mem_filter.mp h1).1
  rw [← Finset.card_union_of_disjoint hdisj]
  have hunion : S.filter (· < j) ∪ Sᶜ.filter (· < j) = Finset.univ.filter (· < j) := by
    ext x; simp [Finset.mem_compl]; tauto
  rw [hunion]
  have h1 : Finset.univ.filter (· < j) = (Finset.range j.1).attach.image
      (fun x => ⟨x.1, lt_trans (Finset.mem_range.mp x.2) j.2⟩) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
    constructor
    · intro hx; exact ⟨x.1, hx, rfl⟩
    · rintro ⟨m, hm, rfl⟩; exact hm
  rw [h1, Finset.card_image_of_injective]
  · simp
  · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)

private lemma subsetInv_eraseSet_mem {n : ℕ} (S : Finset (Fin (n + 1))) (j : Fin (n + 1))
    (hj : j ∈ S) :
    subsetInv S = subsetInv (eraseSet S j) + (Sᶜ.filter (· < j)).card := by
  unfold subsetInv
  rw [← Finset.add_sum_erase S _ hj, add_comm]
  congr 1
  have himg : S.erase j = (eraseSet S j).image j.succAbove := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_image, mem_eraseSet]
    constructor
    · rintro ⟨hxj, hxS⟩
      obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hxj
      exact ⟨i, hxS, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨Fin.succAbove_ne j i, hi⟩
  rw [himg, Finset.sum_image (fun _ _ _ _ h => Fin.succAbove_right_injective h)]
  apply Finset.sum_congr rfl
  intro i _
  have hfilt : Sᶜ.filter (· < j.succAbove i) =
      ((eraseSet S j)ᶜ.filter (· < i)).image j.succAbove := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_image, mem_eraseSet]
    constructor
    · rintro ⟨hxS, hxlt⟩
      have hxj : x ≠ j := fun h => hxS (h ▸ hj)
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hxj
      exact ⟨k, ⟨hxS, (Fin.succAbove_lt_succAbove_iff).mp hxlt⟩, rfl⟩
    · rintro ⟨k, ⟨hkS, hklt⟩, rfl⟩
      exact ⟨hkS, Fin.succAbove_lt_succAbove_iff.mpr hklt⟩
  rw [hfilt, Finset.card_image_of_injective _ Fin.succAbove_right_injective]

private lemma subsetInv_eraseSet_notMem {n : ℕ} (S : Finset (Fin (n + 1))) (j : Fin (n + 1))
    (hj : j ∉ S) :
    subsetInv S = subsetInv (eraseSet S j) + (S.filter (j < ·)).card := by
  unfold subsetInv
  have himg : S = (eraseSet S j).image j.succAbove := by
    ext x
    simp only [Finset.mem_image, mem_eraseSet]
    constructor
    · intro hxS
      have hxj : x ≠ j := fun h => hj (h ▸ hxS)
      obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hxj
      exact ⟨i, hxS, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact hi
  have hsum : ∑ a ∈ S, (Sᶜ.filter (· < a)).card =
      ∑ i ∈ eraseSet S j,
        (((eraseSet S j)ᶜ.filter (· < i)).card + if j < j.succAbove i then 1 else 0) := by
    have hrewrite : ∑ a ∈ S, (Sᶜ.filter (· < a)).card =
        ∑ a ∈ (eraseSet S j).image j.succAbove, (Sᶜ.filter (· < a)).card := by
      congr 1
    rw [hrewrite, Finset.sum_image (fun _ _ _ _ h => Fin.succAbove_right_injective h)]
    apply Finset.sum_congr rfl
    intro i _
    have herase : (Sᶜ.filter (· < j.succAbove i)).erase j =
        ((eraseSet S j)ᶜ.filter (· < i)).image j.succAbove := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_compl, Finset.mem_image,
        mem_eraseSet]
      constructor
      · rintro ⟨hxj, hxS, hxlt⟩
        obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hxj
        exact ⟨k, ⟨hxS, Fin.succAbove_lt_succAbove_iff.mp hxlt⟩, rfl⟩
      · rintro ⟨k, ⟨hkS, hklt⟩, rfl⟩
        exact ⟨Fin.succAbove_ne j k, hkS, Fin.succAbove_lt_succAbove_iff.mpr hklt⟩
    have hcard : ((Sᶜ.filter (· < j.succAbove i)).erase j).card =
        ((eraseSet S j)ᶜ.filter (· < i)).card := by
      rw [herase, Finset.card_image_of_injective _ Fin.succAbove_right_injective]
    by_cases hlt : j < j.succAbove i
    · have hjf : j ∈ Sᶜ.filter (· < j.succAbove i) := by simp [hj, hlt]
      rw [if_pos hlt, ← hcard]
      exact (Finset.card_erase_add_one hjf).symm
    · have hjf : j ∉ Sᶜ.filter (· < j.succAbove i) := by simp [hlt]
      rw [if_neg hlt, add_zero, ← hcard, Finset.erase_eq_of_notMem hjf]
  rw [hsum, Finset.sum_add_distrib]
  congr 1
  have hcardf : (S.filter (j < ·)).card = ∑ a ∈ S, if j < a then 1 else 0 := Finset.card_filter _ _
  rw [hcardf]
  have hrewrite2 : ∑ a ∈ S, (if j < a then 1 else 0) =
      ∑ a ∈ (eraseSet S j).image j.succAbove, (if j < a then 1 else 0) := by
    congr 1
  rw [hrewrite2, Finset.sum_image (fun _ _ _ _ h => Fin.succAbove_right_injective h)]

private lemma card_lt_add_gt {n : ℕ} (S : Finset (Fin n)) (j : Fin n) (hj : j ∉ S) :
    (S.filter (· < j)).card + (S.filter (j < ·)).card = S.card := by
  have hdisj : Disjoint (S.filter (· < j)) (S.filter (j < ·)) :=
    Finset.disjoint_filter.mpr (fun _ _ h1 h2 => lt_asymm h1 h2)
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext x
  simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro hx
    have hne : x ≠ j := fun h => hj (h ▸ hx)
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, h⟩

/-! ## Section 2: General `pfaffianList` algebra over any `CommRing R` -/

private lemma pfaffianList_odd_length {α R : Type} [CommRing R] (M : α → α → R) :
    ∀ (L : List α), Odd L.length → pfaffianList M L = 0 := by
  intro L
  induction hn : L.length using Nat.strong_induction_on generalizing L with
  | _ n ih =>
    intro hodd
    match L with
    | [] => simp at hn; subst hn; exact absurd hodd (by decide)
    | [_] => simp [pfaffianList]
    | a :: b :: rest =>
      rw [pfaffianList]
      apply Finset.sum_eq_zero
      intro j _
      have hjlt : j.1 < rest.length + 1 := j.2
      have hlen : ((b :: rest).eraseIdx j.1).length = rest.length := by
        rw [List.length_eraseIdx]
        simp only [List.length_cons, if_pos hjlt, Nat.add_sub_cancel]
      have hlt : ((b :: rest).eraseIdx j.1).length < n := by
        rw [hlen, ← hn]; simp
      have hodd' : Odd ((b :: rest).eraseIdx j.1).length := by
        rw [hlen]
        have hodd2 : Odd (rest.length + 2) := by
          have : (a :: b :: rest).length = rest.length + 2 := rfl
          rw [← this, hn]; exact hodd
        rcases hodd2 with ⟨k, hk⟩
        exact ⟨k - 1, by omega⟩
      rw [ih _ hlt _ rfl hodd', mul_zero]

private lemma pfaffianList_map_ringHom {α R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (M : α → α → R) :
    ∀ (L : List α), f (pfaffianList M L) = pfaffianList (fun x y => f (M x y)) L := by
  intro L
  induction hn : L.length using Nat.strong_induction_on generalizing L with
  | _ n ih =>
    match L with
    | [] => simp [pfaffianList]
    | [_] => simp [pfaffianList]
    | a :: b :: rest =>
      simp only [pfaffianList, map_sum, map_mul, map_pow, map_neg, map_one]
      apply Finset.sum_congr rfl
      intro j _
      have hlt : ((b :: rest).eraseIdx j.1).length < n := by
        rw [List.length_eraseIdx, if_pos j.2, ← hn]; simp
      rw [ih _ hlt _ rfl]

private lemma pfaffianList_congr {α R : Type} [CommRing R] {M₁ M₂ : α → α → R} :
    ∀ (L : List α), (∀ x ∈ L, ∀ y ∈ L, M₁ x y = M₂ x y) →
      pfaffianList M₁ L = pfaffianList M₂ L := by
  intro L
  induction hn : L.length using Nat.strong_induction_on generalizing L with
  | _ n ih =>
    intro hM
    match L with
    | [] => simp [pfaffianList]
    | [_] => simp [pfaffianList]
    | a :: b :: rest =>
      simp only [pfaffianList]
      apply Finset.sum_congr rfl
      intro j _
      have hlt : ((b :: rest).eraseIdx j.1).length < n := by
        rw [List.length_eraseIdx, if_pos j.2, ← hn]; simp
      have ha : a ∈ a :: b :: rest := by simp
      have hj : (b :: rest).get j ∈ a :: b :: rest :=
        List.mem_cons_of_mem a (List.get_mem _ j)
      rw [hM a ha _ hj]
      congr 1
      apply ih _ hlt _ rfl
      intro x hx y hy
      exact hM x (List.mem_cons_of_mem a (List.mem_of_mem_eraseIdx hx))
        y (List.mem_cons_of_mem a (List.mem_of_mem_eraseIdx hy))

private lemma pfaffianList_ofFn_succ_succ {α R : Type} [CommRing R] (M : α → α → R)
    {n : ℕ} (v : Fin (n + 2) → α) :
    pfaffianList M (List.ofFn v) =
      ∑ j : Fin (n + 1), (-1 : R) ^ j.1 * M (v 0) (v j.succ) *
        pfaffianList M (List.ofFn (v ∘ Fin.succ ∘ j.succAbove)) := by
  rw [List.ofFn_succ, List.ofFn_succ]
  simp only [pfaffianList]
  let tail : List α := v 1 :: List.ofFn (fun i : Fin n => v i.succ.succ)
  have htail : tail = List.ofFn (v ∘ Fin.succ) := by
    show v 1 :: List.ofFn (fun i : Fin n => v i.succ.succ) = List.ofFn (v ∘ Fin.succ)
    rw [List.ofFn_succ]; rfl
  have hlen : tail.length = n + 1 := by simp [tail]
  refine Finset.sum_equiv (Fin.castOrderIso hlen).toEquiv (fun _ => by simp) ?_
  intro j _
  let j' : Fin (n + 1) := (Fin.castOrderIso hlen).toEquiv j
  have hj_eq : j'.1 = j.1 := rfl
  have hget : tail.get j = v j'.succ := by
    have : tail[j.1] = (List.ofFn (v ∘ Fin.succ))[j'.1]'(by rw [List.length_ofFn]; exact j'.2) := by
      simp only [htail, hj_eq]
    rw [List.get_eq_getElem, this, List.getElem_ofFn]; rfl
  have herase : tail.eraseIdx j.1 = List.ofFn (v ∘ Fin.succ ∘ j'.succAbove) := by
    calc tail.eraseIdx j.1
        = (List.ofFn (v ∘ Fin.succ)).eraseIdx j'.1 := by rw [htail, hj_eq]
      _ = List.ofFn (v ∘ Fin.succ ∘ j'.succAbove) := list_ofFn_eraseIdx (v ∘ Fin.succ) j'
  show (-1 : R) ^ j.1 * M (v 0) (tail.get j) * pfaffianList M (tail.eraseIdx j.1) =
    (-1 : R) ^ j'.1 * M (v 0) (v j'.succ) * pfaffianList M (List.ofFn (v ∘ Fin.succ ∘ j'.succAbove))
  rw [hget, herase, hj_eq]

/-- General Lemma 1: Sum-splitting identity `Pf(A' + A'')(L) = ∑_S (-1)^{inv(S)} Pf(A')(L|_S) Pf(A'')(L|_{Sᶜ})`.
Holds for completely arbitrary `A', A''` over any `CommRing R`! -/
private lemma pfaffianList_add {α R : Type} [CommRing R] (A' A'' : α → α → R) :
    ∀ {n : ℕ} (v : Fin n → α),
      pfaffianList (fun x y => A' x y + A'' x y) (List.ofFn v) =
        ∑ S : Finset (Fin n),
          (-1 : R) ^ subsetInv S *
            pfaffianList A' (sublistVec v S) *
            pfaffianList A'' (sublistVec v Sᶜ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v
    match n with
    | 0 =>
      rw [Finset.sum_eq_single (∅ : Finset (Fin 0))]
      · simp [pfaffianList, sublistVec_zero, subsetInv]
      · intro S _ hne; exact absurd (Finset.eq_empty_of_isEmpty S) hne
      · intro h; exact absurd (Finset.mem_univ _) h
    | 1 =>
      simp only [List.ofFn_succ, List.ofFn_zero, pfaffianList]
      symm
      apply Finset.sum_eq_zero
      intro S _
      by_cases h0 : (0 : Fin 1) ∈ S
      · have hS : S = Finset.univ := by ext x; fin_cases x; simp [h0]
        subst hS
        have hlen : (sublistVec v Finset.univ).length = 1 := by simp [sublistVec_length]
        rw [pfaffianList_odd_length A' _ (by rw [hlen]; exact odd_one), mul_zero, zero_mul]
      · have hS : S = ∅ := by ext x; fin_cases x; simp [h0]
        subst hS
        have hlen : (sublistVec v ∅ᶜ).length = 1 := by simp [sublistVec_length]
        rw [pfaffianList_odd_length A'' _ (by rw [hlen]; exact odd_one), mul_zero]
    | m + 2 =>
      rw [pfaffianList_ofFn_succ_succ]
      have hsplit :
          (∑ j : Fin (m + 1), (-1 : R) ^ j.1 * (A' (v 0) (v j.succ) + A'' (v 0) (v j.succ)) *
            pfaffianList (fun x y => A' x y + A'' x y) (List.ofFn (v ∘ Fin.succ ∘ j.succAbove))) =
          (∑ j : Fin (m + 1), ∑ S' : Finset (Fin m),
            (-1 : R) ^ (j.1 + subsetInv S') * A' (v 0) (v j.succ) *
              pfaffianList A' (sublistVec (v ∘ Fin.succ ∘ j.succAbove) S') *
              pfaffianList A'' (sublistVec (v ∘ Fin.succ ∘ j.succAbove) S'ᶜ)) +
          (∑ j : Fin (m + 1), ∑ S' : Finset (Fin m),
            (-1 : R) ^ (j.1 + subsetInv S') * A'' (v 0) (v j.succ) *
              pfaffianList A' (sublistVec (v ∘ Fin.succ ∘ j.succAbove) S') *
              pfaffianList A'' (sublistVec (v ∘ Fin.succ ∘ j.succAbove) S'ᶜ)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        rw [ih m (by omega) (v ∘ Fin.succ ∘ j.succAbove)]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro S' _
        rw [pow_add]; ring
      rw [hsplit]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun S : Finset (Fin (m + 2)) => (0 : Fin (m + 2)) ∈ S)]
      congr 1
      · -- Case `0 ∈ S`
        have hbij :
            (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (m + 2)) => (0 : Fin (m + 2)) ∈ S),
              (-1 : R) ^ subsetInv S * pfaffianList A' (sublistVec v S) *
                pfaffianList A'' (sublistVec v Sᶜ)) =
            ∑ T : Finset (Fin (m + 1)),
              (-1 : R) ^ subsetInv T *
                pfaffianList A' (v 0 :: sublistVec (v ∘ Fin.succ) T) *
                pfaffianList A'' (sublistVec (v ∘ Fin.succ) Tᶜ) := by
          refine Finset.sum_bij (fun S _ => tailSet S) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro S₁ hS₁ S₂ hS₂ hEq
            have h01 : (0 : Fin (m + 2)) ∈ S₁ := (Finset.mem_filter.mp hS₁).2
            have h02 : (0 : Fin (m + 2)) ∈ S₂ := (Finset.mem_filter.mp hS₂).2
            ext x
            refine Fin.cases ?_ ?_ x
            · simp [h01, h02]
            · intro i; exact by simpa [mem_tailSet] using Finset.ext_iff.mp hEq i
          · intro T _
            refine ⟨insert 0 (T.image Fin.succ), ?_, ?_⟩
            · simp
            · ext i; simp [mem_tailSet, Fin.succ_ne_zero]
          · intro S hS
            have h0 : (0 : Fin (m + 2)) ∈ S := (Finset.mem_filter.mp hS).2
            have h0c : (0 : Fin (m + 2)) ∉ Sᶜ := by simp [h0]
            rw [subsetInv_succ, if_pos h0, zero_add,
              sublistVec_succ v S, if_pos h0,
              sublistVec_succ v Sᶜ, if_neg h0c, tailSet_compl]
        rw [hbij]
        have hexp : ∀ T : Finset (Fin (m + 1)),
            (-1 : R) ^ subsetInv T *
              pfaffianList A' (v 0 :: sublistVec (v ∘ Fin.succ) T) *
              pfaffianList A'' (sublistVec (v ∘ Fin.succ) Tᶜ) =
            ∑ j ∈ T,
              (-1 : R) ^ (j.1 + subsetInv (eraseSet T j)) * A' (v 0) (v j.succ) *
                pfaffianList A' (sublistVec (v ∘ Fin.succ ∘ j.succAbove) (eraseSet T j)) *
                pfaffianList A'' (sublistVec (v ∘ Fin.succ ∘ j.succAbove) (eraseSet T j)ᶜ) := by
          intro T
          cases hL : sublistVec (v ∘ Fin.succ) T with
          | nil =>
            have hT : T = ∅ := by
              have hcard := sublistVec_length (v ∘ Fin.succ) T
              rw [hL] at hcard
              exact Finset.card_eq_zero.mp hcard.symm
            subst hT; simp [pfaffianList]
          | cons b rest =>
            simp only [pfaffianList, Finset.mul_sum, Finset.sum_mul]
            have hcardT : T.card = (b :: rest).length := by
              rw [← sublistVec_length (v ∘ Fin.succ) T, hL]
            refine (Finset.sum_bij
              (fun (j : Fin (m + 1)) (hj : j ∈ T) =>
                (⟨(T.filter (· < j)).card, by
                  rw [← hcardT]
                  exact Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨j, hj, lt_irrefl j⟩)⟩ :
                  Fin (b :: rest).length))
              (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_).symm
            · intro j₁ hj₁ j₂ hj₂ heq
              have hval : (T.filter (· < j₁)).card = (T.filter (· < j₂)).card :=
                congrArg Fin.val heq
              rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
              · exfalso
                have hss : T.filter (· < j₁) ⊂ T.filter (· < j₂) := by
                  rw [Finset.ssubset_iff_subset_ne]
                  refine ⟨fun x hx => ?_, fun heq' => ?_⟩
                  · simp only [Finset.mem_filter] at hx ⊢
                    exact ⟨hx.1, lt_trans hx.2 hlt⟩
                  · have : j₁ ∈ T.filter (· < j₂) := Finset.mem_filter.mpr ⟨hj₁, hlt⟩
                    rw [← heq'] at this
                    exact lt_irrefl j₁ (Finset.mem_filter.mp this).2
                exact ne_of_lt (Finset.card_lt_card hss) hval
              · rfl
              · exfalso
                have hss : T.filter (· < j₂) ⊂ T.filter (· < j₁) := by
                  rw [Finset.ssubset_iff_subset_ne]
                  refine ⟨fun x hx => ?_, fun heq' => ?_⟩
                  · simp only [Finset.mem_filter] at hx ⊢
                    exact ⟨hx.1, lt_trans hx.2 hgt⟩
                  · have : j₂ ∈ T.filter (· < j₁) := Finset.mem_filter.mpr ⟨hj₂, hgt⟩
                    rw [← heq'] at this
                    exact lt_irrefl j₂ (Finset.mem_filter.mp this).2
                exact ne_of_gt (Finset.card_lt_card hss) hval
            · intro r _
              let j : Fin (m + 1) := T.orderEmbOfFin hcardT r
              have hj : j ∈ T := Finset.orderEmbOfFin_mem T hcardT r
              refine ⟨j, hj, Fin.ext ?_⟩
              dsimp only
              have hfilt : T.filter (· < j) =
                  (Finset.univ.filter (· < r)).image (T.orderEmbOfFin hcardT) := by
                ext x
                simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨hxT, hxlt⟩
                  have hrange := Finset.range_orderEmbOfFin T hcardT
                  have hximg : x ∈ Set.range (T.orderEmbOfFin hcardT) := by
                    rw [hrange]; exact hxT
                  rcases hximg with ⟨q, rfl⟩
                  exact ⟨q, (T.orderEmbOfFin hcardT).lt_iff_lt.mp hxlt, rfl⟩
                · rintro ⟨q, hqlt, rfl⟩
                  exact ⟨Finset.orderEmbOfFin_mem T hcardT q,
                    (T.orderEmbOfFin hcardT).lt_iff_lt.mpr hqlt⟩
              rw [hfilt, Finset.card_image_of_injective _ (T.orderEmbOfFin hcardT).injective]
              have := card_lt_add_compl (∅ : Finset (Fin (b :: rest).length)) r
              simpa using this
            · intro j hj
              have hmem := sublistVec_eraseSet_mem (v ∘ Fin.succ) T j hj
              have hnotmem := sublistVec_eraseSet_notMem (v ∘ Fin.succ) Tᶜ j (by simp [hj])
              rw [eraseSet_compl] at hnotmem
              have hget : (b :: rest).get
                  ⟨(T.filter (· < j)).card, by
                    rw [← hcardT]
                    exact Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨j, hj, lt_irrefl j⟩)⟩ =
                  v j.succ := by
                rw [List.get_eq_getElem]
                have h2 : (sublistVec (v ∘ Fin.succ) T)[(T.filter (· < j)).card]'(by
                    rw [sublistVec_length]
                    exact Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨j, hj, lt_irrefl j⟩)) =
                    v j.succ := hmem.2
                simpa [hL] using h2
              have herase : (b :: rest).eraseIdx (T.filter (· < j)).card =
                  sublistVec (v ∘ Fin.succ ∘ j.succAbove) (eraseSet T j) := by
                rw [← hL, ← hmem.1]; rfl
              rw [hget, herase, ← hnotmem]
              have hinv : subsetInv T + (T.filter (· < j)).card =
                  j.1 + subsetInv (eraseSet T j) := by
                rw [subsetInv_eraseSet_mem T j hj]
                have := card_lt_add_compl T j
                omega
              calc (-1 : R) ^ (j.1 + subsetInv (eraseSet T j)) * A' (v 0) (v j.succ) *
                    pfaffianList A' (sublistVec (v ∘ Fin.succ ∘ j.succAbove) (eraseSet T j)) *
                    pfaffianList A'' (sublistVec (v ∘ Fin.succ ∘ j.succAbove) (eraseSet T j)ᶜ)
                  = (-1 : R) ^ (subsetInv T + (T.filter (· < j)).card) * A' (v 0) (v j.succ) *
                    pfaffianList A' (sublistVec (v ∘ Fin.succ ∘ j.succAbove) (eraseSet T j)) *
                    pfaffianList A'' (sublistVec (v ∘ Fin.succ ∘ j.succAbove) (eraseSet T j)ᶜ) := by
                      rw [hinv]
                _ = (-1 : R) ^ subsetInv T *
                      ((-1 : R) ^ (T.filter (· < j)).card * A' (v 0) (v j.succ) *
                        pfaffianList A' (sublistVec (v ∘ Fin.succ ∘ j.succAbove) (eraseSet T j))) *
                      pfaffianList A'' (sublistVec (v ∘ Fin.succ ∘ j.succAbove) (eraseSet T j)ᶜ) := by
                      rw [pow_add]; ring
        simp_rw [hexp]
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij
          (fun (p : Σ _ : Fin (m + 1), Finset (Fin m)) _ =>
            (⟨insert p.1 (p.2.image p.1.succAbove), p.1⟩ : Σ _ : Finset (Fin (m + 1)), Fin (m + 1)))
          ?_ ?_ ?_ ?_
        · intro p _; simp
        · intro p₁ _ p₂ _ heq
          have hj : p₁.1 = p₂.1 := congrArg Sigma.snd heq
          cases p₁ with | mk j₁ S₁ =>
          cases p₂ with | mk j₂ S₂ =>
          simp only at hj; subst hj
          have hT : insert j₁ (S₁.image j₁.succAbove) = insert j₁ (S₂.image j₁.succAbove) :=
            congrArg Sigma.fst heq
          congr 1
          ext i
          have hmem := Finset.ext_iff.mp hT (j₁.succAbove i)
          simp only [Finset.mem_insert, Fin.succAbove_ne, false_or, Finset.mem_image,
            Fin.succAbove_right_injective.eq_iff, exists_eq_right] at hmem
          exact hmem
        · intro q hq
          have hjT : q.2 ∈ q.1 := by simpa using hq
          refine ⟨⟨q.2, eraseSet q.1 q.2⟩, Finset.mem_univ _, ?_⟩
          refine Sigma.ext ?_ (heq_of_eq rfl)
          ext x
          simp only [Finset.mem_insert, Finset.mem_image, mem_eraseSet]
          constructor
          · rintro (rfl | ⟨i, hi, rfl⟩)
            · exact hjT
            · exact hi
          · intro hx
            by_cases hxj : x = q.2
            · exact Or.inl hxj
            · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hxj
              exact Or.inr ⟨i, hx, rfl⟩
        · intro p _
          have her : eraseSet (insert p.1 (p.2.image p.1.succAbove)) p.1 = p.2 := by
            ext i
            simp [mem_eraseSet, Fin.succAbove_ne, Fin.succAbove_right_injective.eq_iff]
          simp only [her]
      · -- Case `0 ∉ S`
        have hbij :
            (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (m + 2)) => (0 : Fin (m + 2)) ∉ S),
              (-1 : R) ^ subsetInv S * pfaffianList A' (sublistVec v S) *
                pfaffianList A'' (sublistVec v Sᶜ)) =
            ∑ T : Finset (Fin (m + 1)),
              (-1 : R) ^ (T.card + subsetInv T) *
                pfaffianList A' (sublistVec (v ∘ Fin.succ) T) *
                pfaffianList A'' (v 0 :: sublistVec (v ∘ Fin.succ) Tᶜ) := by
          refine Finset.sum_bij (fun S _ => tailSet S) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro S₁ hS₁ S₂ hS₂ hEq
            have h01 : (0 : Fin (m + 2)) ∉ S₁ := (Finset.mem_filter.mp hS₁).2
            have h02 : (0 : Fin (m + 2)) ∉ S₂ := (Finset.mem_filter.mp hS₂).2
            ext x
            refine Fin.cases ?_ ?_ x
            · simp [h01, h02]
            · intro i; exact by simpa [mem_tailSet] using Finset.ext_iff.mp hEq i
          · intro T _
            refine ⟨T.image Fin.succ, ?_, ?_⟩
            · simp [Fin.succ_ne_zero]
            · ext i; simp [mem_tailSet]
          · intro S hS
            have h0 : (0 : Fin (m + 2)) ∉ S := (Finset.mem_filter.mp hS).2
            have h0c : (0 : Fin (m + 2)) ∈ Sᶜ := by simp [h0]
            rw [subsetInv_succ, if_neg h0,
              sublistVec_succ v S, if_neg h0,
              sublistVec_succ v Sᶜ, if_pos h0c, tailSet_compl]
        rw [hbij]
        have hexp : ∀ T : Finset (Fin (m + 1)),
            (-1 : R) ^ (T.card + subsetInv T) *
              pfaffianList A' (sublistVec (v ∘ Fin.succ) T) *
              pfaffianList A'' (v 0 :: sublistVec (v ∘ Fin.succ) Tᶜ) =
            ∑ j ∈ Tᶜ,
              (-1 : R) ^ (j.1 + subsetInv (eraseSet T j)) * A'' (v 0) (v j.succ) *
                pfaffianList A' (sublistVec (v ∘ Fin.succ ∘ j.succAbove) (eraseSet T j)) *
                pfaffianList A'' (sublistVec (v ∘ Fin.succ ∘ j.succAbove) (eraseSet T j)ᶜ) := by
          intro T
          cases hL : sublistVec (v ∘ Fin.succ) Tᶜ with
          | nil =>
            have hTc : Tᶜ = ∅ := by
              have hcard := sublistVec_length (v ∘ Fin.succ) Tᶜ
              rw [hL] at hcard
              exact Finset.card_eq_zero.mp hcard.symm
            rw [hTc]; simp [pfaffianList]
          | cons b rest =>
            simp only [pfaffianList, Finset.mul_sum]
            have hcardTc : Tᶜ.card = (b :: rest).length := by
              rw [← sublistVec_length (v ∘ Fin.succ) Tᶜ, hL]
            refine (Finset.sum_bij
              (fun (j : Fin (m + 1)) (hj : j ∈ Tᶜ) =>
                (⟨(Tᶜ.filter (· < j)).card, by
                  rw [← hcardTc]
                  exact Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨j, hj, lt_irrefl j⟩)⟩ :
                  Fin (b :: rest).length))
              (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_).symm
            · intro j₁ hj₁ j₂ hj₂ heq
              have hval : (Tᶜ.filter (· < j₁)).card = (Tᶜ.filter (· < j₂)).card :=
                congrArg Fin.val heq
              rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
              · exfalso
                have hss : Tᶜ.filter (· < j₁) ⊂ Tᶜ.filter (· < j₂) := by
                  rw [Finset.ssubset_iff_subset_ne]
                  refine ⟨fun x hx => ?_, fun heq' => ?_⟩
                  · simp only [Finset.mem_filter] at hx ⊢
                    exact ⟨hx.1, lt_trans hx.2 hlt⟩
                  · have : j₁ ∈ Tᶜ.filter (· < j₂) := Finset.mem_filter.mpr ⟨hj₁, hlt⟩
                    rw [← heq'] at this
                    exact lt_irrefl j₁ (Finset.mem_filter.mp this).2
                exact ne_of_lt (Finset.card_lt_card hss) hval
              · rfl
              · exfalso
                have hss : Tᶜ.filter (· < j₂) ⊂ Tᶜ.filter (· < j₁) := by
                  rw [Finset.ssubset_iff_subset_ne]
                  refine ⟨fun x hx => ?_, fun heq' => ?_⟩
                  · simp only [Finset.mem_filter] at hx ⊢
                    exact ⟨hx.1, lt_trans hx.2 hgt⟩
                  · have : j₂ ∈ Tᶜ.filter (· < j₁) := Finset.mem_filter.mpr ⟨hj₂, hgt⟩
                    rw [← heq'] at this
                    exact lt_irrefl j₂ (Finset.mem_filter.mp this).2
                exact ne_of_gt (Finset.card_lt_card hss) hval
            · intro r _
              let j : Fin (m + 1) := Tᶜ.orderEmbOfFin hcardTc r
              have hj : j ∈ Tᶜ := Finset.orderEmbOfFin_mem Tᶜ hcardTc r
              refine ⟨j, hj, Fin.ext ?_⟩
              dsimp only
              have hfilt : Tᶜ.filter (· < j) =
                  (Finset.univ.filter (· < r)).image (Tᶜ.orderEmbOfFin hcardTc) := by
                ext x
                simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨hxT, hxlt⟩
                  have hrange := Finset.range_orderEmbOfFin Tᶜ hcardTc
                  have hximg : x ∈ Set.range (Tᶜ.orderEmbOfFin hcardTc) := by
                    rw [hrange]; exact hxT
                  rcases hximg with ⟨q, rfl⟩
                  exact ⟨q, (Tᶜ.orderEmbOfFin hcardTc).lt_iff_lt.mp hxlt, rfl⟩
                · rintro ⟨q, hqlt, rfl⟩
                  exact ⟨Finset.orderEmbOfFin_mem Tᶜ hcardTc q,
                    (Tᶜ.orderEmbOfFin hcardTc).lt_iff_lt.mpr hqlt⟩
              rw [hfilt, Finset.card_image_of_injective _ (Tᶜ.orderEmbOfFin hcardTc).injective]
              have := card_lt_add_compl (∅ : Finset (Fin (b :: rest).length)) r
              simpa using this
            · intro j hj
              have hjT : j ∉ T := Finset.mem_compl.mp hj
              have hmem := sublistVec_eraseSet_mem (v ∘ Fin.succ) Tᶜ j hj
              have hnotmem := sublistVec_eraseSet_notMem (v ∘ Fin.succ) T j hjT
              rw [eraseSet_compl] at hmem
              have hget : (b :: rest).get
                  ⟨(Tᶜ.filter (· < j)).card, by
                    rw [← hcardTc]
                    exact Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨j, hj, lt_irrefl j⟩)⟩ =
                  v j.succ := by
                rw [List.get_eq_getElem]
                have h2 : (sublistVec (v ∘ Fin.succ) Tᶜ)[(Tᶜ.filter (· < j)).card]'(by
                    rw [sublistVec_length]
                    exact Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨j, hj, lt_irrefl j⟩)) =
                    v j.succ := hmem.2
                simpa [hL] using h2
              have herase : (b :: rest).eraseIdx (Tᶜ.filter (· < j)).card =
                  sublistVec (v ∘ Fin.succ ∘ j.succAbove) (eraseSet T j)ᶜ := by
                rw [← hL, ← hmem.1]; rfl
              rw [hget, herase, ← hnotmem]
              have hinv1 := subsetInv_eraseSet_notMem T j hjT
              have hinv2 := card_lt_add_compl T j
              have hinv3 := card_lt_add_gt T j hjT
              have hexp_eq :
                  (T.card + subsetInv T) + (Tᶜ.filter (· < j)).card =
                  (j.1 + subsetInv (eraseSet T j)) + 2 * (T.filter (j < ·)).card := by
                omega
              have hsign : (-1 : R) ^ ((T.card + subsetInv T) + (Tᶜ.filter (· < j)).card) =
                  (-1 : R) ^ (j.1 + subsetInv (eraseSet T j)) := by
                rw [hexp_eq, pow_add, pow_mul]
                simp
              calc (-1 : R) ^ (j.1 + subsetInv (eraseSet T j)) * A'' (v 0) (v j.succ) *
                    pfaffianList A' (sublistVec (v ∘ Fin.succ ∘ j.succAbove) (eraseSet T j)) *
                    pfaffianList A'' (sublistVec (v ∘ Fin.succ ∘ j.succAbove) (eraseSet T j)ᶜ)
                  = (-1 : R) ^ ((T.card + subsetInv T) + (Tᶜ.filter (· < j)).card) *
                    A'' (v 0) (v j.succ) *
                    pfaffianList A' (sublistVec (v ∘ Fin.succ ∘ j.succAbove) (eraseSet T j)) *
                    pfaffianList A'' (sublistVec (v ∘ Fin.succ ∘ j.succAbove) (eraseSet T j)ᶜ) := by
                      rw [hsign]
                _ = (-1 : R) ^ (T.card + subsetInv T) *
                      pfaffianList A' (sublistVec (v ∘ Fin.succ ∘ j.succAbove) (eraseSet T j)) *
                      ((-1 : R) ^ (Tᶜ.filter (· < j)).card * A'' (v 0) (v j.succ) *
                        pfaffianList A'' (sublistVec (v ∘ Fin.succ ∘ j.succAbove) (eraseSet T j)ᶜ)) := by
                      rw [pow_add]; ring
        simp_rw [hexp]
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij
          (fun (p : Σ _ : Fin (m + 1), Finset (Fin m)) _ =>
            (⟨p.2.image p.1.succAbove, p.1⟩ : Σ _ : Finset (Fin (m + 1)), Fin (m + 1)))
          ?_ ?_ ?_ ?_
        · intro p _; simp [Fin.succAbove_ne]
        · intro p₁ _ p₂ _ heq
          have hj : p₁.1 = p₂.1 := congrArg Sigma.snd heq
          cases p₁ with | mk j₁ S₁ =>
          cases p₂ with | mk j₂ S₂ =>
          simp only at hj; subst hj
          have hT : S₁.image j₁.succAbove = S₂.image j₁.succAbove :=
            congrArg Sigma.fst heq
          congr 1
          ext i
          have hmem := Finset.ext_iff.mp hT (j₁.succAbove i)
          simp only [Finset.mem_image, Fin.succAbove_right_injective.eq_iff,
            exists_eq_right] at hmem
          exact hmem
        · intro q hq
          have hjT : q.2 ∉ q.1 := by simpa using hq
          refine ⟨⟨q.2, eraseSet q.1 q.2⟩, Finset.mem_univ _, ?_⟩
          refine Sigma.ext ?_ (heq_of_eq rfl)
          ext x
          simp only [Finset.mem_image, mem_eraseSet]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact hi
          · intro hx
            have hxj : x ≠ q.2 := fun h => hjT (h ▸ hx)
            obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hxj
            exact ⟨i, hx, rfl⟩
        · intro p _
          have her : eraseSet (p.2.image p.1.succAbove) p.1 = p.2 := by
            ext i
            simp [mem_eraseSet, Fin.succAbove_right_injective.eq_iff]
          simp only [her]

/-- General Lemma 2: Block-diagonal Pfaffian splits across `L₁ ++ L₂`. -/
private lemma pfaffianList_append_block {α R : Type} [CommRing R] (A : α → α → R) :
    ∀ (L₁ L₂ : List α), (∀ x ∈ L₁, ∀ y ∈ L₂, A x y = 0) →
      pfaffianList A (L₁ ++ L₂) = pfaffianList A L₁ * pfaffianList A L₂ := by
  intro L₁
  induction hn : L₁.length using Nat.strong_induction_on generalizing L₁ with
  | _ n ih =>
    intro L₂ hzero
    match L₁ with
    | [] => simp [pfaffianList]
    | [a] =>
      simp only [List.singleton_append, pfaffianList, zero_mul]
      cases L₂ with
      | nil => simp [pfaffianList]
      | cons b rest =>
        simp only [pfaffianList]
        apply Finset.sum_eq_zero
        intro j _
        rw [hzero a (by simp) ((b :: rest).get j) (List.get_mem _ j), mul_zero, zero_mul]
    | a :: b :: rest =>
      have hcons : (a :: b :: rest) ++ L₂ = a :: b :: (rest ++ L₂) := rfl
      rw [hcons]
      simp only [pfaffianList]
      have htail_eq : b :: (rest ++ L₂) = (b :: rest) ++ L₂ := rfl
      rw [htail_eq]
      have htail_len : ((b :: rest) ++ L₂).length = (b :: rest).length + L₂.length :=
        List.length_append
      rw [Finset.sum_mul]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin ((b :: rest) ++ L₂).length => j.1 < (b :: rest).length)]
      have hsecond :
          ∑ j ∈ Finset.univ.filter (fun j : Fin ((b :: rest) ++ L₂).length => ¬ j.1 < (b :: rest).length),
            (-1 : R) ^ j.1 * A a (((b :: rest) ++ L₂).get j) *
              pfaffianList A (((b :: rest) ++ L₂).eraseIdx j.1) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hge : (b :: rest).length ≤ j.1 := Nat.le_of_not_lt (Finset.mem_filter.mp hj).2
        have hmem : ((b :: rest) ++ L₂).get j ∈ L₂ := by
          rw [List.get_eq_getElem, List.getElem_append_right hge]
          exact List.getElem_mem _
        rw [hzero a (by simp) _ hmem, mul_zero, zero_mul]
      rw [hsecond, add_zero]
      refine Finset.sum_bij
        (fun j hj => (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin (b :: rest).length))
        (fun _ _ => Finset.mem_univ _)
        (fun j₁ _ j₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.1, by rw [htail_len]; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
        ?_
      intro j hj
      have hlt : j.1 < (b :: rest).length := (Finset.mem_filter.mp hj).2
      have hget : ((b :: rest) ++ L₂).get j = (b :: rest).get ⟨j.1, hlt⟩ := by
        rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_append_left hlt]
      have herase : ((b :: rest) ++ L₂).eraseIdx j.1 = ((b :: rest).eraseIdx j.1) ++ L₂ :=
        List.eraseIdx_append_of_lt_length hlt L₂
      rw [hget, herase]
      have hlen_lt : ((b :: rest).eraseIdx j.1).length < n := by
        rw [List.length_eraseIdx, if_pos hlt, ← hn]; simp
      have hzero' : ∀ x ∈ (b :: rest).eraseIdx j.1, ∀ y ∈ L₂, A x y = 0 := fun x hx y hy =>
        hzero x (List.mem_cons_of_mem a (List.mem_of_mem_eraseIdx hx)) y hy
      rw [ih _ hlen_lt _ rfl L₂ hzero']
      ring

/-- General Lemma 3: Congruence / pullback formula for `pfaffianList (Bᵀ · K · B)`. -/
private lemma pfaffianList_pullback {α U R : Type} [CommRing R] [Fintype U]
    (B : α → U → R) (K : U → U → R) :
    ∀ {n : ℕ} (v : Fin n → α),
      pfaffianList (fun x y => ∑ u : U, ∑ w : U, B x u * B y w * K u w) (List.ofFn v) =
        ∑ f : Fin n → U, (∏ i : Fin n, B (v i) (f i)) * pfaffianList K (List.ofFn f) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v
    match n with
    | 0 => simp [pfaffianList]
    | 1 => simp [List.ofFn_succ, pfaffianList]
    | m + 2 =>
      rw [pfaffianList_ofFn_succ_succ]
      have hrhs :
          (∑ f : Fin (m + 2) → U, (∏ i : Fin (m + 2), B (v i) (f i)) * pfaffianList K (List.ofFn f)) =
          ∑ j : Fin (m + 1), ∑ f : Fin (m + 2) → U,
            (-1 : R) ^ j.1 * (∏ i : Fin (m + 2), B (v i) (f i)) *
              K (f 0) (f j.succ) *
              pfaffianList K (List.ofFn (f ∘ Fin.succ ∘ j.succAbove)) := by
        conv_lhs =>
          arg 2; ext f
          rw [pfaffianList_ofFn_succ_succ, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        apply Finset.sum_congr rfl; intro f _; ring
      rw [hrhs]
      apply Finset.sum_congr rfl
      intro j _
      rw [ih m (by omega) (v ∘ Fin.succ ∘ j.succAbove)]
      simp only [Finset.mul_sum, Finset.sum_mul]
      calc (∑ g : Fin m → U, ∑ u : U, ∑ w : U,
              (-1 : R) ^ j.1 * (B (v 0) u * B (v j.succ) w * K u w) *
                ((∏ i : Fin m, B ((v ∘ Fin.succ ∘ j.succAbove) i) (g i)) *
                  pfaffianList K (List.ofFn g)))
          = ∑ p : (U × U) × (Fin m → U),
              (-1 : R) ^ j.1 * (B (v 0) p.1.1 * B (v j.succ) p.1.2 *
                (∏ i : Fin m, B (v (j.succAbove i).succ) (p.2 i))) *
                K p.1.1 p.1.2 * pfaffianList K (List.ofFn p.2) := by
              conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
              apply Finset.sum_congr rfl; intro g _
              conv_rhs => rw [Fintype.sum_prod_type]
              apply Finset.sum_congr rfl; intro u _
              apply Finset.sum_congr rfl; intro w _
              simp only [Function.comp_apply]; ring
        _ = ∑ f : Fin (m + 2) → U,
              (-1 : R) ^ j.1 * (∏ i : Fin (m + 2), B (v i) (f i)) *
                K (f 0) (f j.succ) *
                pfaffianList K (List.ofFn (f ∘ Fin.succ ∘ j.succAbove)) := by
              let toFn : (U × U) × (Fin m → U) → Fin (m + 2) → U := fun p =>
                @Fin.cons (m + 1) (fun _ => U) p.1.1 (@Fin.insertNth m (fun _ => U) j p.1.2 p.2)
              refine Finset.sum_bij (fun p _ => toFn p) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
              · intro p₁ _ p₂ _ heq
                have h0 : p₁.1.1 = p₂.1.1 := by
                  have := congrFun heq 0; simpa [toFn] using this
                have hj' : p₁.1.2 = p₂.1.2 := by
                  have := congrFun heq j.succ; simpa [toFn, Fin.insertNth_apply_same] using this
                have hg : p₁.2 = p₂.2 := by
                  ext i
                  have := congrFun heq (j.succAbove i).succ
                  simpa [toFn, Fin.insertNth_apply_succAbove] using this
                exact Prod.ext (Prod.ext h0 hj') hg
              · intro f _
                refine ⟨⟨(f 0, f j.succ), f ∘ Fin.succ ∘ j.succAbove⟩, Finset.mem_univ _, ?_⟩
                ext x
                refine Fin.cases ?_ ?_ x
                · simp [toFn]
                · intro y
                  simp only [toFn, Fin.cons_succ]
                  by_cases hy : y = j
                  · subst hy; simp [Fin.insertNth_apply_same]
                  · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hy
                    simp [Fin.insertNth_apply_succAbove]
              · intro p _
                have hprod : (∏ i : Fin (m + 2), B (v i) (toFn p i)) =
                    B (v 0) p.1.1 * B (v j.succ) p.1.2 *
                      ∏ i : Fin m, B (v (j.succAbove i).succ) (p.2 i) := by
                  rw [Fin.prod_univ_succ]
                  simp only [toFn, Fin.cons_zero, Fin.cons_succ]
                  rw [Fin.prod_univ_succAbove _ j, Fin.insertNth_apply_same]
                  simp only [Fin.insertNth_apply_succAbove]
                  ring
                have htail : (toFn p ∘ Fin.succ ∘ j.succAbove) = p.2 := by
                  ext i; simp [toFn, Fin.insertNth_apply_succAbove]
                rw [hprod, htail]
                simp [toFn, Fin.insertNth_apply_same]

/-! ### Section 2b: Alternating property of `pfaffianList` (all characteristics) and bipartite formula -/

private lemma sum_offdiag_cancel {n : ℕ} {R : Type} [CommRing R]
    (g : Fin n → Fin n → R) (hdiag : ∀ i, g i i = 0) (hskew : ∀ i j, g j i = - g i j) :
    ∑ i : Fin n, ∑ j : Fin n, g i j = 0 := by
  have h1 : ∑ i : Fin n, ∑ j : Fin n, g i j =
      ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2), (g p.1 p.2 + g p.2 p.1) := by
    rw [← Fintype.sum_prod_type (f := fun p : Fin n × Fin n => g p.1 p.2)]
    have hsplit : (Finset.univ : Finset (Fin n × Fin n)) =
        (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)) ∪
        ((Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1)) ∪
         (Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2))) := by
      ext p; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      rcases lt_trichotomy p.1 p.2 with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
    have hd1 : Disjoint (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2))
        ((Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1)) ∪
         (Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2))) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      have hp1 : p.1 < p.2 := (Finset.mem_filter.mp h1).2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h2
      rcases h2 with h | h
      · exact lt_asymm hp1 h
      · exact ne_of_lt hp1 h
    have hd2 : Disjoint (Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1))
        (Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2)) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      exact ne_of_gt (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    conv_lhs => rw [hsplit, Finset.sum_union hd1, Finset.sum_union hd2]
    have hzero : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2), g p.1 p.2 = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      have heq : p.1 = p.2 := (Finset.mem_filter.mp hp).2
      rw [heq, hdiag]
    rw [hzero, add_zero, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp; simp [(Finset.mem_filter.mp hp).2]
    · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq; exact ⟨(q.2, q.1), by simp [(Finset.mem_filter.mp hq).2], by simp⟩
    · intro p _; rfl
  rw [h1]
  apply Finset.sum_eq_zero
  intro p _
  rw [hskew p.1 p.2, add_neg_cancel]

/-- Double-erase commutes on distinct positions in a list. -/
private lemma eraseIdx_succAbove_comm {α : Type} {n : ℕ} (v : Fin (n + 2) → α)
    (i : Fin (n + 2)) (k : Fin (n + 1)) :
    let j : Fin (n + 2) := i.succAbove k
    let k' : Fin (n + 1) := (Fin.exists_succAbove_eq (Fin.succAbove_ne i k).symm).choose
    List.ofFn (v ∘ i.succAbove ∘ k.succAbove) = List.ofFn (v ∘ j.succAbove ∘ k'.succAbove) ∧
    (i < j → k.1 = j.1 - 1 ∧ k'.1 = i.1) ∧
    (j < i → k.1 = j.1 ∧ k'.1 = i.1 - 1) := by
  dsimp only
  set j : Fin (n + 2) := i.succAbove k
  set hk' := (Fin.exists_succAbove_eq (Fin.succAbove_ne i k).symm).choose_spec
  set k' : Fin (n + 1) := (Fin.exists_succAbove_eq (Fin.succAbove_ne i k).symm).choose
  have h1 : i < j → k.1 = j.1 - 1 ∧ k'.1 = i.1 := by
    intro hlt
    have hk_eq : j = k.succ := by
      have : ¬ k.castSucc < i := by
        intro hc
        have : j = k.castSucc := Fin.succAbove_of_castSucc_lt i k hc
        rw [this] at hlt
        exact lt_asymm hc hlt
      exact Fin.succAbove_of_le_castSucc i k (le_of_not_gt this)
    have hk'_eq : i = k'.castSucc := by
      by_cases hc : k'.castSucc < j
      · rw [← hk', Fin.succAbove_of_castSucc_lt j k' hc]
      · exfalso
        have : i = k'.succ := by rw [← hk', Fin.succAbove_of_le_castSucc j k' (le_of_not_gt hc)]
        have hle : j ≤ k'.castSucc := le_of_not_gt hc
        have : j < i := lt_of_le_of_lt hle (by rw [this]; exact @Fin.castSucc_lt_succ _ k')
        exact lt_asymm hlt this
    constructor
    · rw [hk_eq]; simp
    · rw [hk'_eq]; rfl
  have h2 : j < i → k.1 = j.1 ∧ k'.1 = i.1 - 1 := by
    intro hlt
    have hk_eq : j = k.castSucc := by
      by_cases hc : k.castSucc < i
      · exact Fin.succAbove_of_castSucc_lt i k hc
      · exfalso
        have : j = k.succ := Fin.succAbove_of_le_castSucc i k (le_of_not_gt hc)
        have : i < j := lt_of_le_of_lt (le_of_not_gt hc) (by rw [this]; exact @Fin.castSucc_lt_succ _ k)
        exact lt_asymm hlt this
    have hk'_eq : i = k'.succ := by
      have : ¬ k'.castSucc < j := by
        intro hc
        have : i = k'.castSucc := by rw [← hk', Fin.succAbove_of_castSucc_lt j k' hc]
        rw [this] at hlt
        exact lt_asymm hc hlt
      rw [← hk', Fin.succAbove_of_le_castSucc j k' (le_of_not_gt this)]
    constructor
    · rw [hk_eq]; rfl
    · rw [hk'_eq]; simp
  have hlist : List.ofFn (v ∘ i.succAbove ∘ k.succAbove) =
      List.ofFn (v ∘ j.succAbove ∘ k'.succAbove) := by
    congr 1
    funext x
    simp only [Function.comp_apply]
    congr 1
    have hval_sa : ∀ {m : ℕ} (p : Fin (m + 1)) (q : Fin m),
        (p.succAbove q).1 = if q.1 < p.1 then q.1 else q.1 + 1 := by
      intro m p q
      simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
      split_ifs <;> simp
    apply Fin.ext
    rw [hval_sa, hval_sa, hval_sa, hval_sa]
    rcases lt_or_gt_of_ne (Fin.succAbove_ne i k).symm with hlt | hlt
    · obtain ⟨hk_val, hk'_val⟩ := h1 hlt
      have hij : i.1 < j.1 := hlt
      split_ifs <;> omega
    · obtain ⟨hk_val, hk'_val⟩ := h2 hlt
      have hji : j.1 < i.1 := hlt
      split_ifs <;> omega
  exact ⟨hlist, h1, h2⟩

private lemma pfaffianList_dup_head_ofFn {α R : Type} [CommRing R] {M : α → α → R}
    (hdiag : ∀ x, M x x = 0) (a : α) :
    ∀ {n : ℕ} (r : Fin n → α), pfaffianList M (a :: a :: List.ofFn r) = 0
  | 0, r => by simp [pfaffianList, hdiag]
  | 1, r => by simp [List.ofFn_succ, pfaffianList, hdiag]
  | m + 2, r => by
    let v : Fin (m + 4) → α :=
      @Fin.cons (m + 3) (fun _ => α) a (@Fin.cons (m + 2) (fun _ => α) a r)
    have hv : a :: a :: List.ofFn r = List.ofFn v := by
      simp [v, List.ofFn_succ]
    rw [hv, pfaffianList_ofFn_succ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul]
    have h0zero : M (v 0) (v (0 : Fin (m + 3)).succ) = 0 := hdiag a
    rw [h0zero, zero_mul, zero_add]
    have hstep : ∀ i : Fin (m + 2),
        (-1 : R) ^ i.succ.1 * M (v 0) (v i.succ.succ) *
          pfaffianList M (List.ofFn (v ∘ Fin.succ ∘ i.succ.succAbove)) =
        ∑ k : Fin (m + 1),
          (-1 : R) ^ (i.1 + 1 + k.1) * M a (r i) * M a (r (i.succAbove k)) *
            pfaffianList M (List.ofFn (r ∘ i.succAbove ∘ k.succAbove)) := by
      intro i
      have hfn : v ∘ Fin.succ ∘ i.succ.succAbove = @Fin.cons (m + 1) (fun _ => α) a (r ∘ i.succAbove) := by
        ext x
        refine Fin.cases ?_ ?_ x
        · simp [v, Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero i)]
        · intro y
          simp [v]
      rw [hfn, pfaffianList_ofFn_succ_succ, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      have hcomp : (@Fin.cons (m + 1) (fun _ => α) a (r ∘ i.succAbove) ∘ Fin.succ ∘ k.succAbove) =
          r ∘ i.succAbove ∘ k.succAbove := by
        ext x; rfl
      rw [hcomp]
      have hv0 : v 0 = a := rfl
      have hvi : v i.succ.succ = r i := rfl
      rw [hv0, hvi]
      simp only [Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_succ, pow_add]
      ring
    simp_rw [hstep]
    let G : Fin (m + 2) → Fin (m + 2) → R := fun i j =>
      if h : i = j then 0
      else
        let k := (Fin.exists_succAbove_eq (Ne.symm h)).choose
        (-1 : R) ^ (i.1 + 1 + k.1) * M a (r i) * M a (r j) *
          pfaffianList M (List.ofFn (r ∘ i.succAbove ∘ k.succAbove))
    have hsumG : (∑ i : Fin (m + 2), ∑ k : Fin (m + 1),
        (-1 : R) ^ (i.1 + 1 + k.1) * M a (r i) * M a (r (i.succAbove k)) *
          pfaffianList M (List.ofFn (r ∘ i.succAbove ∘ k.succAbove))) =
        ∑ i : Fin (m + 2), ∑ j : Fin (m + 2), G i j := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Fin.sum_univ_succAbove _ i]
      have hzero : G i i = 0 := by simp [G]
      rw [hzero, zero_add]
      apply Finset.sum_congr rfl
      intro k _
      have hne : i ≠ i.succAbove k := (Fin.succAbove_ne i k).symm
      simp only [G, dif_neg hne]
      have hk : (Fin.exists_succAbove_eq hne.symm).choose = k :=
        Fin.succAbove_right_injective (Fin.exists_succAbove_eq hne.symm).choose_spec
      rw [hk]
    rw [hsumG]
    apply sum_offdiag_cancel G (fun i => by simp [G])
    intro i j
    by_cases hij : i = j
    · subst hij; simp [G]
    · have hji : j ≠ i := Ne.symm hij
      simp only [G, dif_neg hij, dif_neg hji]
      set k := (Fin.exists_succAbove_eq hji).choose
      have hk_spec : i.succAbove k = j := (Fin.exists_succAbove_eq hji).choose_spec
      have hcomm := eraseIdx_succAbove_comm r i k
      set k' := (Fin.exists_succAbove_eq (Fin.succAbove_ne i k).symm).choose
      have hk'_eq : (Fin.exists_succAbove_eq hij).choose = k' := by
        apply Fin.succAbove_right_injective (p := j)
        rw [(Fin.exists_succAbove_eq hij).choose_spec]
        change i = j.succAbove k'
        rw [← hk_spec]
        exact ((Fin.exists_succAbove_eq (Fin.succAbove_ne i k).symm).choose_spec).symm
      rw [hk'_eq]
      have hlist : List.ofFn (r ∘ j.succAbove ∘ k'.succAbove) =
          List.ofFn (r ∘ i.succAbove ∘ k.succAbove) := by
        simpa [hk_spec] using hcomm.1.symm
      rw [hlist]
      have hsign : (-1 : R) ^ (j.1 + 1 + k'.1) = - (-1 : R) ^ (i.1 + 1 + k.1) := by
        rcases lt_or_gt_of_ne hij with hlt | hlt
        · have h1 := hcomm.2.1 (by simpa [hk_spec] using hlt)
          have h1a : k.1 = j.1 - 1 := by simpa [hk_spec] using h1.1
          have h1b : k'.1 = i.1 := h1.2
          have hjpos : 1 ≤ j.1 := by have : i.1 < j.1 := hlt; omega
          have heq : j.1 + 1 + k'.1 = (i.1 + 1 + k.1) + 1 := by omega
          rw [heq, pow_succ]; ring
        · have h2 := hcomm.2.2 (by simpa [hk_spec] using hlt)
          have h2a : k.1 = j.1 := by simpa [hk_spec] using h2.1
          have h2b : k'.1 = i.1 - 1 := h2.2
          have hipos : 1 ≤ i.1 := by have : j.1 < i.1 := hlt; omega
          have heq : i.1 + 1 + k.1 = (j.1 + 1 + k'.1) + 1 := by omega
          rw [heq, pow_succ]; ring
      rw [hsign]; ring

private lemma pfaffianList_dup_head {α R : Type} [CommRing R] {M : α → α → R}
    (hdiag : ∀ x, M x x = 0) (a : α) (rest : List α) :
    pfaffianList M (a :: a :: rest) = 0 := by
  rw [← List.ofFn_get rest]
  exact pfaffianList_dup_head_ofFn hdiag a rest.get

private lemma pfaffianList_swap_head_ofFn {α R : Type} [CommRing R] {M : α → α → R}
    (hskew : ∀ x y, M y x = - M x y) (a b : α) :
    ∀ {n : ℕ} (r : Fin n → α),
      pfaffianList M (a :: b :: List.ofFn r) + pfaffianList M (b :: a :: List.ofFn r) = 0
  | 0, r => by simp [pfaffianList]; rw [hskew a b]; ring
  | 1, r => by simp [List.ofFn_succ, pfaffianList]
  | m + 2, r => by
    let v₁ : Fin (m + 4) → α :=
      @Fin.cons (m + 3) (fun _ => α) a (@Fin.cons (m + 2) (fun _ => α) b r)
    let v₂ : Fin (m + 4) → α :=
      @Fin.cons (m + 3) (fun _ => α) b (@Fin.cons (m + 2) (fun _ => α) a r)
    have hv₁ : a :: b :: List.ofFn r = List.ofFn v₁ := by
      conv_rhs => rw [List.ofFn_succ, List.ofFn_succ]
      rfl
    have hv₂ : b :: a :: List.ofFn r = List.ofFn v₂ := by
      conv_rhs => rw [List.ofFn_succ, List.ofFn_succ]
      rfl
    rw [hv₁, hv₂, pfaffianList_ofFn_succ_succ, pfaffianList_ofFn_succ_succ]
    conv_lhs =>
      arg 1
      rw [Fin.sum_univ_succ]
    conv_lhs =>
      arg 2
      rw [Fin.sum_univ_succ]
    have hhead :
        ((-1 : R) ^ (0 : Fin (m + 3)).1 * M (v₁ 0) (v₁ (0 : Fin (m + 3)).succ) *
          pfaffianList M (List.ofFn (v₁ ∘ Fin.succ ∘ (0 : Fin (m + 3)).succAbove))) +
        ((-1 : R) ^ (0 : Fin (m + 3)).1 * M (v₂ 0) (v₂ (0 : Fin (m + 3)).succ) *
          pfaffianList M (List.ofFn (v₂ ∘ Fin.succ ∘ (0 : Fin (m + 3)).succAbove))) = 0 := by
      have h1 : v₁ ∘ Fin.succ ∘ (0 : Fin (m + 3)).succAbove = r := by ext x; simp [v₁]
      have h2 : v₂ ∘ Fin.succ ∘ (0 : Fin (m + 3)).succAbove = r := by ext x; simp [v₂]
      have hv10 : v₁ 0 = a := rfl
      have hv11 : v₁ (0 : Fin (m + 3)).succ = b := rfl
      have hv20 : v₂ 0 = b := rfl
      have hv21 : v₂ (0 : Fin (m + 3)).succ = a := rfl
      rw [h1, h2, hv10, hv11, hv20, hv21, hskew a b]
      simp only [Fin.val_zero, pow_zero, one_mul]
      ring
    have hexp : ∀ (x y : α) (v : Fin (m + 4) → α),
        v = @Fin.cons (m + 3) (fun _ => α) x (@Fin.cons (m + 2) (fun _ => α) y r) →
        (∑ i : Fin (m + 2), (-1 : R) ^ i.succ.1 * M (v 0) (v i.succ.succ) *
          pfaffianList M (List.ofFn (v ∘ Fin.succ ∘ i.succ.succAbove))) =
        ∑ i : Fin (m + 2), ∑ k : Fin (m + 1),
          (-1 : R) ^ (i.1 + 1 + k.1) * M x (r i) * M y (r (i.succAbove k)) *
            pfaffianList M (List.ofFn (r ∘ i.succAbove ∘ k.succAbove)) := by
      intro x y v hv
      apply Finset.sum_congr rfl
      intro i _
      have hfn : v ∘ Fin.succ ∘ i.succ.succAbove = @Fin.cons (m + 1) (fun _ => α) y (r ∘ i.succAbove) := by
        ext z
        refine Fin.cases ?_ ?_ z
        · simp [hv, Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero i)]
        · intro w; simp [hv]
      rw [hfn, pfaffianList_ofFn_succ_succ, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      have hcomp : (@Fin.cons (m + 1) (fun _ => α) y (r ∘ i.succAbove) ∘ Fin.succ ∘ k.succAbove) =
          r ∘ i.succAbove ∘ k.succAbove := by
        ext z; rfl
      rw [hcomp]
      simp only [hv, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.val_succ, pow_add]
      ring
    have hrearr : ∀ A B C D : R, (A + B) + (C + D) = (A + C) + (B + D) := fun _ _ _ _ => by ring
    rw [hrearr, hhead, zero_add, hexp a b v₁ rfl, hexp b a v₂ rfl]
    let F : Fin (m + 2) → Fin (m + 2) → R := fun i j =>
      if h : i = j then 0
      else
        let k := (Fin.exists_succAbove_eq (Ne.symm h)).choose
        (-1 : R) ^ (i.1 + 1 + k.1) * M a (r i) * M b (r j) *
          pfaffianList M (List.ofFn (r ∘ i.succAbove ∘ k.succAbove))
    let G : Fin (m + 2) → Fin (m + 2) → R := fun j i =>
      if h : j = i then 0
      else
        let k' := (Fin.exists_succAbove_eq (Ne.symm h)).choose
        (-1 : R) ^ (j.1 + 1 + k'.1) * M b (r j) * M a (r i) *
          pfaffianList M (List.ofFn (r ∘ j.succAbove ∘ k'.succAbove))
    have hF : (∑ i : Fin (m + 2), ∑ k : Fin (m + 1),
        (-1 : R) ^ (i.1 + 1 + k.1) * M a (r i) * M b (r (i.succAbove k)) *
          pfaffianList M (List.ofFn (r ∘ i.succAbove ∘ k.succAbove))) =
        ∑ i : Fin (m + 2), ∑ j : Fin (m + 2), F i j := by
      apply Finset.sum_congr rfl; intro i _
      rw [Fin.sum_univ_succAbove _ i]
      simp only [F, dif_pos rfl, zero_add]
      apply Finset.sum_congr rfl; intro k _
      have hne : i ≠ i.succAbove k := (Fin.succAbove_ne i k).symm
      rw [dif_neg hne]
      have hk : (Fin.exists_succAbove_eq hne.symm).choose = k :=
        Fin.succAbove_right_injective (Fin.exists_succAbove_eq hne.symm).choose_spec
      rw [hk]
    have hG : (∑ j : Fin (m + 2), ∑ k : Fin (m + 1),
        (-1 : R) ^ (j.1 + 1 + k.1) * M b (r j) * M a (r (j.succAbove k)) *
          pfaffianList M (List.ofFn (r ∘ j.succAbove ∘ k.succAbove))) =
        ∑ j : Fin (m + 2), ∑ i : Fin (m + 2), G j i := by
      apply Finset.sum_congr rfl; intro j _
      rw [Fin.sum_univ_succAbove _ j]
      simp only [G, dif_pos rfl, zero_add]
      apply Finset.sum_congr rfl; intro k _
      have hne : j ≠ j.succAbove k := (Fin.succAbove_ne j k).symm
      rw [dif_neg hne]
      have hk : (Fin.exists_succAbove_eq hne.symm).choose = k :=
        Fin.succAbove_right_injective (Fin.exists_succAbove_eq hne.symm).choose_spec
      rw [hk]
    rw [hF, hG, Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := G),
      ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero; intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero; intro j _
    by_cases hij : i = j
    · subst hij; simp [F, G]
    · have hji : j ≠ i := Ne.symm hij
      simp only [F, G, dif_neg hij, dif_neg hji]
      set k := (Fin.exists_succAbove_eq hji).choose
      have hk_spec : i.succAbove k = j := (Fin.exists_succAbove_eq hji).choose_spec
      have hcomm := eraseIdx_succAbove_comm r i k
      set k' := (Fin.exists_succAbove_eq (Fin.succAbove_ne i k).symm).choose
      have hk'_eq : (Fin.exists_succAbove_eq hij).choose = k' := by
        apply Fin.succAbove_right_injective (p := j)
        rw [(Fin.exists_succAbove_eq hij).choose_spec]
        change i = j.succAbove k'
        rw [← hk_spec]
        exact ((Fin.exists_succAbove_eq (Fin.succAbove_ne i k).symm).choose_spec).symm
      rw [hk'_eq]
      have hlist : List.ofFn (r ∘ j.succAbove ∘ k'.succAbove) =
          List.ofFn (r ∘ i.succAbove ∘ k.succAbove) := by
        simpa [hk_spec] using hcomm.1.symm
      rw [hlist]
      have hsign : (-1 : R) ^ (j.1 + 1 + k'.1) = - (-1 : R) ^ (i.1 + 1 + k.1) := by
        rcases lt_or_gt_of_ne hij with hlt | hlt
        · have h1 := hcomm.2.1 (by simpa [hk_spec] using hlt)
          have h1a : k.1 = j.1 - 1 := by simpa [hk_spec] using h1.1
          have h1b : k'.1 = i.1 := h1.2
          have hjpos : 1 ≤ j.1 := by have : i.1 < j.1 := hlt; omega
          have heq : j.1 + 1 + k'.1 = (i.1 + 1 + k.1) + 1 := by omega
          rw [heq, pow_succ]; ring
        · have h2 := hcomm.2.2 (by simpa [hk_spec] using hlt)
          have h2a : k.1 = j.1 := by simpa [hk_spec] using h2.1
          have h2b : k'.1 = i.1 - 1 := h2.2
          have hipos : 1 ≤ i.1 := by have : j.1 < i.1 := hlt; omega
          have heq : i.1 + 1 + k.1 = (j.1 + 1 + k'.1) + 1 := by omega
          rw [heq, pow_succ]; ring
      rw [hsign]; ring

private lemma pfaffianList_swap_head {α R : Type} [CommRing R] {M : α → α → R}
    (hskew : ∀ x y, M y x = - M x y) (a b : α) (rest : List α) :
    pfaffianList M (a :: b :: rest) + pfaffianList M (b :: a :: rest) = 0 := by
  rw [← List.ofFn_get rest]
  exact pfaffianList_swap_head_ofFn hskew a b rest.get

private lemma pfaffianList_swap_adj {α R : Type} [CommRing R] {M : α → α → R}
    (hskew : ∀ x y, M y x = - M x y) :
    ∀ (L₁ L₂ : List α) (a b : α),
      pfaffianList M (L₁ ++ a :: b :: L₂) = - pfaffianList M (L₁ ++ b :: a :: L₂) := by
  intro L₁
  induction hn : L₁.length using Nat.strong_induction_on generalizing L₁ with
  | _ n ih =>
    intro L₂ a b
    match L₁ with
    | [] =>
      simp only [List.nil_append]
      exact eq_neg_of_add_eq_zero_left (pfaffianList_swap_head hskew a b L₂)
    | x :: L₁' =>
      let tail₁ : List α := L₁' ++ a :: b :: L₂
      let tail₂ : List α := L₁' ++ b :: a :: L₂
      have hlen : tail₁.length = tail₂.length := by simp [tail₁, tail₂]
      have hne₁ : tail₁ ≠ [] := by simp [tail₁]
      have hne₂ : tail₂ ≠ [] := by simp [tail₂]
      -- Unfold pfaffianList on `x :: tail₁` and `x :: tail₂`
      have hunf : ∀ (t : List α), t ≠ [] →
          pfaffianList M (x :: t) =
            ∑ j : Fin t.length, (-1 : R) ^ j.1 * M x (t.get j) * pfaffianList M (t.eraseIdx j.1) := by
        intro t ht
        cases t with
        | nil => exact absurd rfl ht
        | cons y r => simp [pfaffianList]
      rw [show (x :: L₁') ++ a :: b :: L₂ = x :: tail₁ from rfl,
        show (x :: L₁') ++ b :: a :: L₂ = x :: tail₂ from rfl,
        hunf tail₁ hne₁, hunf tail₂ hne₂]
      -- Reindex second sum via the transposition swapping `L₁'.length` and `L₁'.length + 1`
      let k₀ : Fin tail₁.length := ⟨L₁'.length, by simp [tail₁]⟩
      let k₁ : Fin tail₁.length := ⟨L₁'.length + 1, by simp [tail₁]⟩
      let σ : Fin tail₁.length ≃ Fin tail₂.length :=
        (Equiv.swap k₀ k₁).trans (Fin.castOrderIso hlen).toEquiv
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_equiv σ (fun _ => by simp) ?_
      intro j _
      by_cases h0 : j = k₀
      · subst h0
        have hσ : σ k₀ = ⟨L₁'.length + 1, by simp [tail₂]⟩ := by
          apply Fin.ext; simp [σ, k₀, k₁]
        have hget₁ : tail₁.get k₀ = a := by
          simp [tail₁, k₀, List.get_eq_getElem]
        have hget₂ : tail₂.get (σ k₀) = a := by
          rw [hσ]; simp [tail₂, List.get_eq_getElem]
        have her₁ : tail₁.eraseIdx k₀.1 = L₁' ++ b :: L₂ := by
          simp [tail₁, k₀, List.eraseIdx_append_of_length_le]
        have her₂ : tail₂.eraseIdx (σ k₀).1 = L₁' ++ b :: L₂ := by
          rw [hσ]; simp [tail₂, List.eraseIdx_append_of_length_le]
        rw [hget₁, hget₂, her₁, her₂, hσ]
        simp only [k₀, pow_succ]; ring
      · by_cases h1 : j = k₁
        · subst h1
          have hσ : σ k₁ = ⟨L₁'.length, by simp [tail₂]⟩ := by
            apply Fin.ext; simp [σ, k₀, k₁]
          have hget₁ : tail₁.get k₁ = b := by
            simp [tail₁, k₁, List.get_eq_getElem]
          have hget₂ : tail₂.get (σ k₁) = b := by
            rw [hσ]; simp [tail₂, List.get_eq_getElem]
          have her₁ : tail₁.eraseIdx k₁.1 = L₁' ++ a :: L₂ := by
            simp [tail₁, k₁, List.eraseIdx_append_of_length_le]
          have her₂ : tail₂.eraseIdx (σ k₁).1 = L₁' ++ a :: L₂ := by
            rw [hσ]; simp [tail₂, List.eraseIdx_append_of_length_le]
          rw [hget₁, hget₂, her₁, her₂, hσ]
          simp only [k₁, pow_succ]; ring
        · have hσ_val : (σ j).1 = j.1 := by
            simp [σ, Equiv.swap_apply_of_ne_of_ne h0 h1]
          have hne0 : j.1 ≠ L₁'.length := fun h => h0 (Fin.ext h)
          have hne1 : j.1 ≠ L₁'.length + 1 := fun h => h1 (Fin.ext h)
          by_cases hlt : j.1 < L₁'.length
          · have hget₁ : tail₁.get j = L₁'[j.1] := by
              simp [tail₁, List.get_eq_getElem, List.getElem_append_left hlt]
            have hget₂ : tail₂.get (σ j) = L₁'[j.1] := by
              simp [tail₂, List.get_eq_getElem, hσ_val, List.getElem_append_left hlt]
            have her₁ : tail₁.eraseIdx j.1 = L₁'.eraseIdx j.1 ++ a :: b :: L₂ :=
              List.eraseIdx_append_of_lt_length hlt _
            have her₂ : tail₂.eraseIdx (σ j).1 = L₁'.eraseIdx j.1 ++ b :: a :: L₂ := by
              rw [hσ_val]; exact List.eraseIdx_append_of_lt_length hlt _
            have hlt_n : (L₁'.eraseIdx j.1).length < n := by
              rw [List.length_eraseIdx, if_pos hlt, ← hn]; simp
            rw [hget₁, hget₂, her₁, her₂, hσ_val, ih _ hlt_n _ rfl L₂ a b]
            ring
          · have hgt : L₁'.length + 2 ≤ j.1 := by omega
            let idx := j.1 - (L₁'.length + 2)
            have hidx_lt : idx < L₂.length := by
              have := j.2; simp only [tail₁, List.length_append, List.length_cons] at this; omega
            have hget₁ : tail₁.get j = L₂[idx] := by
              have hge : L₁'.length ≤ j.1 := by omega
              rw [List.get_eq_getElem]
              simp only [tail₁, List.getElem_append_right hge]
              have hsub : j.1 - L₁'.length = idx + 2 := by omega
              simp [hsub]
            have hget₂ : tail₂.get (σ j) = L₂[idx] := by
              have hge : L₁'.length ≤ (σ j).1 := by omega
              rw [List.get_eq_getElem]
              simp only [tail₂, List.getElem_append_right hge]
              have hsub : (σ j).1 - L₁'.length = idx + 2 := by omega
              simp [hsub]
            have her₁ : tail₁.eraseIdx j.1 = L₁' ++ a :: b :: L₂.eraseIdx idx := by
              have hge : L₁'.length ≤ j.1 := by omega
              simp only [tail₁, List.eraseIdx_append_of_length_le hge]
              have hsub : j.1 - L₁'.length = idx + 2 := by omega
              simp [hsub]
            have her₂ : tail₂.eraseIdx (σ j).1 = L₁' ++ b :: a :: L₂.eraseIdx idx := by
              have hge : L₁'.length ≤ (σ j).1 := by omega
              simp only [tail₂, List.eraseIdx_append_of_length_le hge]
              have hsub : (σ j).1 - L₁'.length = idx + 2 := by omega
              simp [hsub]
            have hlt_n : L₁'.length < n := by rw [← hn]; simp
            rw [hget₁, hget₂, her₁, her₂, hσ_val, ih _ hlt_n _ rfl (L₂.eraseIdx idx) a b]
            ring

private lemma pfaffianList_dup_adj {α R : Type} [CommRing R] {M : α → α → R}
    (hdiag : ∀ x, M x x = 0) :
    ∀ (L₁ L₂ : List α) (a : α), pfaffianList M (L₁ ++ a :: a :: L₂) = 0 := by
  intro L₁
  induction hn : L₁.length using Nat.strong_induction_on generalizing L₁ with
  | _ n ih =>
    intro L₂ a
    match L₁ with
    | [] =>
      simp only [List.nil_append]
      exact pfaffianList_dup_head hdiag a L₂
    | x :: L₁' =>
      let tail : List α := L₁' ++ a :: a :: L₂
      have hne : tail ≠ [] := by simp [tail]
      have hunf : pfaffianList M (x :: tail) =
          ∑ j : Fin tail.length, (-1 : R) ^ j.1 * M x (tail.get j) *
            pfaffianList M (tail.eraseIdx j.1) := by
        cases h : tail with
        | nil => exact absurd h hne
        | cons y r => simp [pfaffianList]
      rw [show (x :: L₁') ++ a :: a :: L₂ = x :: tail from rfl, hunf]
      let k₀ : Fin tail.length := ⟨L₁'.length, by simp [tail]⟩
      let k₁ : Fin tail.length := ⟨L₁'.length + 1, by simp [tail]⟩
      have hk01 : k₀ ≠ k₁ := fun h => by have := congrArg Fin.val h; simp [k₀, k₁] at this
      -- Terms `j ∉ {k₀, k₁}` vanish by IH; terms `k₀` and `k₁` cancel directly!
      rw [← Finset.sum_subset (s₁ := {k₀, k₁}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hk01]
        have hget₀ : tail.get k₀ = a := by simp [tail, k₀, List.get_eq_getElem]
        have hget₁ : tail.get k₁ = a := by simp [tail, k₁, List.get_eq_getElem]
        have her₀ : tail.eraseIdx k₀.1 = L₁' ++ a :: L₂ := by
          simp [tail, k₀, List.eraseIdx_append_of_length_le]
        have her₁ : tail.eraseIdx k₁.1 = L₁' ++ a :: L₂ := by
          simp [tail, k₁, List.eraseIdx_append_of_length_le]
        rw [hget₀, hget₁, her₀, her₁]
        simp only [k₀, k₁, pow_succ]; ring
      · intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        have hne0 : j.1 ≠ L₁'.length := fun h => hj.1 (Fin.ext h)
        have hne1 : j.1 ≠ L₁'.length + 1 := fun h => hj.2 (Fin.ext h)
        by_cases hlt : j.1 < L₁'.length
        · have her : tail.eraseIdx j.1 = L₁'.eraseIdx j.1 ++ a :: a :: L₂ :=
            List.eraseIdx_append_of_lt_length hlt _
          have hlt_n : (L₁'.eraseIdx j.1).length < n := by
            rw [List.length_eraseIdx, if_pos hlt, ← hn]; simp
          rw [her, ih _ hlt_n _ rfl L₂ a, mul_zero]
        · have hgt : L₁'.length + 2 ≤ j.1 := by omega
          let idx := j.1 - (L₁'.length + 2)
          have her : tail.eraseIdx j.1 = L₁' ++ a :: a :: L₂.eraseIdx idx := by
            have hge : L₁'.length ≤ j.1 := by omega
            simp only [tail, List.eraseIdx_append_of_length_le hge]
            have hsub : j.1 - L₁'.length = idx + 2 := by omega
            simp [hsub]
          have hlt_n : L₁'.length < n := by rw [← hn]; simp
          rw [her, ih _ hlt_n _ rfl (L₂.eraseIdx idx) a, mul_zero]

private lemma pfaffianList_swap_elem_list {α R : Type} [CommRing R] {M : α → α → R}
    (hskew : ∀ x y, M y x = - M x y) :
    ∀ (L₁ A L₂ : List α) (a : α),
      pfaffianList M (L₁ ++ a :: A ++ L₂) =
        (-1 : R) ^ A.length * pfaffianList M (L₁ ++ A ++ a :: L₂) := by
  intro L₁ A
  induction A generalizing L₁ with
  | nil => intro L₂ a; simp
  | cons b A' ih =>
    intro L₂ a
    calc pfaffianList M (L₁ ++ a :: b :: A' ++ L₂)
        = - pfaffianList M (L₁ ++ b :: a :: A' ++ L₂) := by
          simpa [List.append_assoc] using pfaffianList_swap_adj hskew L₁ (A' ++ L₂) a b
      _ = - ((-1 : R) ^ A'.length * pfaffianList M ((L₁ ++ [b]) ++ A' ++ a :: L₂)) := by
          have := ih (L₁ ++ [b]) L₂ a
          simpa [List.append_assoc] using congrArg Neg.neg this
      _ = (-1 : R) ^ (b :: A').length * pfaffianList M (L₁ ++ (b :: A') ++ a :: L₂) := by
          simp only [List.length_cons, pow_succ, List.append_assoc, List.singleton_append]
          ring

private lemma pfaffianList_swap_blocks {α R : Type} [CommRing R] {M : α → α → R}
    (hskew : ∀ x y, M y x = - M x y) :
    ∀ (L₁ A B L₂ : List α),
      pfaffianList M (L₁ ++ A ++ B ++ L₂) =
        (-1 : R) ^ (A.length * B.length) * pfaffianList M (L₁ ++ B ++ A ++ L₂) := by
  intro L₁ A
  induction A generalizing L₁ with
  | nil => intro B L₂; simp
  | cons a A' ih =>
    intro B L₂
    have h1 : L₁ ++ (a :: A') ++ B ++ L₂ = L₁ ++ a :: (A' ++ B ++ L₂) := by simp [List.append_assoc]
    have h2 := ih (L₁ ++ [a]) B L₂
    have h3 := pfaffianList_swap_elem_list hskew L₁ B (A' ++ L₂) a
    calc pfaffianList M (L₁ ++ (a :: A') ++ B ++ L₂)
        = pfaffianList M ((L₁ ++ [a]) ++ A' ++ B ++ L₂) := by simp [List.append_assoc]
      _ = (-1 : R) ^ (A'.length * B.length) * pfaffianList M ((L₁ ++ [a]) ++ B ++ A' ++ L₂) := h2
      _ = (-1 : R) ^ (A'.length * B.length) *
            ((-1 : R) ^ B.length * pfaffianList M (L₁ ++ B ++ a :: (A' ++ L₂))) := by
          congr 1
          simpa [List.append_assoc] using h3
      _ = (-1 : R) ^ ((a :: A').length * B.length) *
            pfaffianList M (L₁ ++ B ++ (a :: A') ++ L₂) := by
          simp only [List.length_cons, Nat.succ_mul, pow_add, List.append_assoc, List.cons_append]
          ring

private lemma list_ofFn_split_two {α : Type} {n : ℕ} (v : Fin n → α) {i j : Fin n} (hlt : i < j) :
    let L₁ : List α := (List.ofFn v).take i.1
    let Mid : List α := ((List.ofFn v).drop (i.1 + 1)).take (j.1 - i.1 - 1)
    let L₂ : List α := (List.ofFn v).drop (j.1 + 1)
    List.ofFn v = L₁ ++ v i :: Mid ++ v j :: L₂ ∧
    List.ofFn (v ∘ Equiv.swap i j) = L₁ ++ v j :: Mid ++ v i :: L₂ := by
  dsimp only
  have hi_lt : i.1 < j.1 := hlt
  have hj_lt : j.1 < n := j.2
  have hdrop_i : (List.ofFn v).drop i.1 = v i :: (List.ofFn v).drop (i.1 + 1) := by
    rw [List.drop_eq_getElem_cons (by simp)]
    simp
  have hdrop_j : (List.ofFn v).drop j.1 = v j :: (List.ofFn v).drop (j.1 + 1) := by
    rw [List.drop_eq_getElem_cons (by simp)]
    simp
  have hmid : ((List.ofFn v).drop (i.1 + 1)) =
      ((List.ofFn v).drop (i.1 + 1)).take (j.1 - i.1 - 1) ++ v j :: (List.ofFn v).drop (j.1 + 1) := by
    conv_lhs => rw [← List.take_append_drop (j.1 - i.1 - 1) ((List.ofFn v).drop (i.1 + 1))]
    rw [List.drop_drop, show (i.1 + 1) + (j.1 - i.1 - 1) = j.1 by omega, hdrop_j]
  have hv_eq : List.ofFn v =
      (List.ofFn v).take i.1 ++ v i :: ((List.ofFn v).drop (i.1 + 1)).take (j.1 - i.1 - 1) ++
        v j :: (List.ofFn v).drop (j.1 + 1) := by
    conv_lhs =>
      rw [← List.take_append_drop i.1 (List.ofFn v), hdrop_i, hmid]
    simp [List.append_assoc]
  have htake_sw : (List.ofFn (v ∘ Equiv.swap i j)).take i.1 = (List.ofFn v).take i.1 := by
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      simp only [List.getElem_take, List.getElem_ofFn, Function.comp_apply]
      have hk_lt : k < i.1 := by simpa [List.length_take] using hk1
      have hne1 : (⟨k, by omega⟩ : Fin n) ≠ i := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have hne2 : (⟨k, by omega⟩ : Fin n) ≠ j := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  have hmid_sw : ((List.ofFn (v ∘ Equiv.swap i j)).drop (i.1 + 1)).take (j.1 - i.1 - 1) =
      ((List.ofFn v).drop (i.1 + 1)).take (j.1 - i.1 - 1) := by
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, Function.comp_apply]
      have hk_lt : k < j.1 - i.1 - 1 := by
        have := hk1; simp only [List.length_take, List.length_drop, List.length_ofFn, lt_min_iff] at this
        exact this.1
      have hne1 : (⟨i.1 + 1 + k, by omega⟩ : Fin n) ≠ i := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      have hne2 : (⟨i.1 + 1 + k, by omega⟩ : Fin n) ≠ j := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  have hdrop_sw : (List.ofFn (v ∘ Equiv.swap i j)).drop (j.1 + 1) = (List.ofFn v).drop (j.1 + 1) := by
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      have hk_lt : j.1 + 1 + k < n := by
        simp only [List.length_drop, List.length_ofFn] at hk2; omega
      simp only [List.getElem_drop, List.getElem_ofFn, Function.comp_apply]
      have hne1 : (⟨j.1 + 1 + k, hk_lt⟩ : Fin n) ≠ i := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      have hne2 : (⟨j.1 + 1 + k, hk_lt⟩ : Fin n) ≠ j := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  have hsw_eq : List.ofFn (v ∘ Equiv.swap i j) =
      (List.ofFn v).take i.1 ++ v j :: ((List.ofFn v).drop (i.1 + 1)).take (j.1 - i.1 - 1) ++
        v i :: (List.ofFn v).drop (j.1 + 1) := by
    have hdrop_i' : (List.ofFn (v ∘ Equiv.swap i j)).drop i.1 =
        v j :: (List.ofFn (v ∘ Equiv.swap i j)).drop (i.1 + 1) := by
      rw [List.drop_eq_getElem_cons (by simp)]
      simp [Equiv.swap_apply_left]
    have hdrop_j' : (List.ofFn (v ∘ Equiv.swap i j)).drop j.1 =
        v i :: (List.ofFn (v ∘ Equiv.swap i j)).drop (j.1 + 1) := by
      rw [List.drop_eq_getElem_cons (by simp)]
      simp [Equiv.swap_apply_right]
    have hmid' : (List.ofFn (v ∘ Equiv.swap i j)).drop (i.1 + 1) =
        ((List.ofFn (v ∘ Equiv.swap i j)).drop (i.1 + 1)).take (j.1 - i.1 - 1) ++
          v i :: (List.ofFn (v ∘ Equiv.swap i j)).drop (j.1 + 1) := by
      conv_lhs => rw [← List.take_append_drop (j.1 - i.1 - 1) ((List.ofFn (v ∘ Equiv.swap i j)).drop (i.1 + 1))]
      rw [List.drop_drop, show (i.1 + 1) + (j.1 - i.1 - 1) = j.1 by omega, hdrop_j']
    conv_lhs =>
      rw [← List.take_append_drop i.1 (List.ofFn (v ∘ Equiv.swap i j)), hdrop_i', hmid']
    rw [htake_sw, hmid_sw, hdrop_sw]
    simp [List.append_assoc]
  exact ⟨hv_eq, hsw_eq⟩

private lemma pfaffianList_swap_positions {α R : Type} [CommRing R] {M : α → α → R}
    (hskew : ∀ x y, M y x = - M x y) {n : ℕ} (v : Fin n → α) {i j : Fin n} (hlt : i < j) :
    pfaffianList M (List.ofFn (v ∘ Equiv.swap i j)) = - pfaffianList M (List.ofFn v) := by
  have ⟨hv_eq, hswap_eq⟩ := list_ofFn_split_two v hlt
  let L₁ : List α := (List.ofFn v).take i.1
  let Mid : List α := ((List.ofFn v).drop (i.1 + 1)).take (j.1 - i.1 - 1)
  let L₂ : List α := (List.ofFn v).drop (j.1 + 1)
  rw [hv_eq, hswap_eq]
  have step1 := pfaffianList_swap_elem_list hskew L₁ Mid (v i :: L₂) (v j)
  have step2 := pfaffianList_swap_adj hskew (L₁ ++ Mid) L₂ (v j) (v i)
  have step3 := pfaffianList_swap_elem_list hskew L₁ Mid (v j :: L₂) (v i)
  rw [step1, step2, step3]
  ring

private lemma pfaffianList_permute {α R : Type} [CommRing R] {M : α → α → R}
    (hskew : ∀ x y, M y x = - M x y) {n : ℕ} (v : Fin n → α) (σ : Equiv.Perm (Fin n)) :
    pfaffianList M (List.ofFn (v ∘ σ)) = (Equiv.Perm.sign σ : R) * pfaffianList M (List.ofFn v) := by
  induction σ using Equiv.Perm.swap_induction_on generalizing v with
  | one => simp
  | swap_mul f x y hne ih =>
    have hcomp : v ∘ (Equiv.swap x y * f) = (v ∘ Equiv.swap x y) ∘ f := rfl
    rw [hcomp, ih (v ∘ Equiv.swap x y)]
    have hswap : pfaffianList M (List.ofFn (v ∘ Equiv.swap x y)) =
        - pfaffianList M (List.ofFn v) := by
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact pfaffianList_swap_positions hskew v hlt
      · rw [Equiv.swap_comm]; exact pfaffianList_swap_positions hskew v hlt
    rw [hswap, map_mul, Equiv.Perm.sign_swap hne]
    push_cast; ring

private lemma pfaffianList_zero_of_not_injective {α R : Type} [CommRing R] {M : α → α → R}
    (hdiag : ∀ x, M x x = 0) (hskew : ∀ x y, M y x = - M x y)
    {n : ℕ} (v : Fin n → α) (hnot : ¬ Function.Injective v) :
    pfaffianList M (List.ofFn v) = 0 := by
  unfold Function.Injective at hnot
  push Not at hnot
  rcases hnot with ⟨i, j, heq, hne⟩
  wlog hlt : i < j generalizing i j
  · exact this j i heq.symm hne.symm (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)
  have ⟨hv_eq, _⟩ := list_ofFn_split_two v hlt
  let L₁ : List α := (List.ofFn v).take i.1
  let Mid : List α := ((List.ofFn v).drop (i.1 + 1)).take (j.1 - i.1 - 1)
  let L₂ : List α := (List.ofFn v).drop (j.1 + 1)
  rw [hv_eq, pfaffianList_swap_elem_list hskew L₁ Mid (v j :: L₂) (v i), heq,
    pfaffianList_dup_adj hdiag (L₁ ++ Mid) L₂ (v j), mul_zero]

/-- Direct concatenation tuple `Fin (a + b) → α` without `Fin.addCases`. -/
private def concatFn {α : Type} {a b : ℕ} (u : Fin a → α) (v : Fin b → α) : Fin (a + b) → α :=
  fun i => if h : i.1 < a then u ⟨i.1, h⟩ else v ⟨i.1 - a, by omega⟩

private lemma list_ofFn_concatFn {α : Type} {a b : ℕ} (u : Fin a → α) (v : Fin b → α) :
    List.ofFn (concatFn u v) = List.ofFn u ++ List.ofFn v := by
  apply List.ext_getElem
  · simp
  · intro k hk1 hk2
    simp only [List.getElem_ofFn, concatFn]
    by_cases hlt : k < a
    · rw [dif_pos hlt, List.getElem_append_left (by simpa using hlt)]
      simp
    · rw [dif_neg hlt, List.getElem_append_right (by simpa using le_of_not_gt hlt)]
      simp

private lemma pfaffianList_bipartite_ne {α R : Type} [CommRing R] (M : α → α → R) :
    ∀ {r₁ r₂ : ℕ} (u : Fin r₁ → α) (v : Fin r₂ → α),
      (∀ i j, M (u i) (u j) = 0) → (∀ i j, M (v i) (v j) = 0) → r₁ ≠ r₂ →
      pfaffianList M (List.ofFn u ++ List.ofFn v) = 0 := by
  intro r₁
  induction r₁ with
  | zero =>
    intro r₂ u v _ hv hne
    simp only [List.ofFn_zero, List.nil_append]
    match r₂ with
    | 0 => exact absurd rfl hne
    | 1 => simp [List.ofFn_succ, pfaffianList]
    | m + 2 =>
      rw [pfaffianList_ofFn_succ_succ]
      apply Finset.sum_eq_zero; intro j _
      rw [hv, mul_zero, zero_mul]
  | succ r₁ ih =>
    intro r₂ u v hu hv hne
    match r₂ with
    | 0 =>
      simp only [List.ofFn_zero, List.append_nil]
      match r₁ with
      | 0 => simp [List.ofFn_succ, pfaffianList]
      | m + 1 =>
        rw [pfaffianList_ofFn_succ_succ]
        apply Finset.sum_eq_zero; intro j _
        rw [hu, mul_zero, zero_mul]
    | r₂ + 1 =>
      have hne' : r₁ ≠ r₂ := fun h => hne (by omega)
      let w : Fin ((r₁ + r₂) + 2) → α := fun idx =>
        if h : idx.1 < r₁ + 1 then u ⟨idx.1, h⟩ else v ⟨idx.1 - (r₁ + 1), by omega⟩
      have hw : List.ofFn u ++ List.ofFn v = List.ofFn w := by
        rw [← list_ofFn_concatFn]
        apply List.ext_getElem
        · simp; omega
        · intro k hk1 hk2; simp only [List.getElem_ofFn, concatFn, w]
      rw [hw, pfaffianList_ofFn_succ_succ]
      apply Finset.sum_eq_zero
      intro j _
      by_cases hlt : j.1 < r₁
      · have hw0 : w 0 = u 0 := by simp [w]
        have hwj : w j.succ = u ⟨j.1 + 1, by omega⟩ := by
          simp only [w, Fin.val_succ, dif_pos (show j.1 + 1 < r₁ + 1 by omega)]
        rw [hw0, hwj, hu, mul_zero, zero_mul]
      · let j₂ : Fin (r₂ + 1) := ⟨j.1 - r₁, by omega⟩
        have herase : List.ofFn (w ∘ Fin.succ ∘ j.succAbove) =
            List.ofFn (u ∘ Fin.succ) ++ List.ofFn (v ∘ j₂.succAbove) := by
          apply List.ext_getElem
          · simp
          · intro idx hi1 hi2
            have hidx_lt : idx < r₁ + r₂ := by simpa using hi1
            have hsa_val : (j.succAbove ⟨idx, hidx_lt⟩).1 =
                if idx < j.1 then idx else idx + 1 := by
              simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
              split_ifs <;> simp
            simp only [List.getElem_ofFn, Function.comp_apply, w, Fin.val_succ]
            by_cases hk : idx < r₁
            · have hja : (j.succAbove ⟨idx, hidx_lt⟩).1 = idx := by
                rw [hsa_val, if_pos (by omega)]
              rw [dif_pos (by omega), List.getElem_append_left (by simpa using hk)]
              simp only [List.getElem_ofFn, Function.comp_apply]
              congr 1; apply Fin.ext; simp [hja]
            · have hge1 : ¬ (j.succAbove ⟨idx, hidx_lt⟩).1 + 1 < r₁ + 1 := by
                rw [hsa_val]; split_ifs <;> omega
              rw [dif_neg hge1, List.getElem_append_right (by simpa using le_of_not_gt hk)]
              simp only [List.getElem_ofFn, Function.comp_apply, List.length_ofFn]
              congr 1; apply Fin.ext
              have hsa2 : (j₂.succAbove ⟨idx - r₁, by omega⟩).1 =
                  if idx - r₁ < j₂.1 then idx - r₁ else idx - r₁ + 1 := by
                simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
                split_ifs <;> simp
              rw [hsa2]
              dsimp only [j₂]
              rw [hsa_val]
              split_ifs <;> omega
        rw [herase, ih (u ∘ Fin.succ) (v ∘ j₂.succAbove)
          (fun a b => hu _ _) (fun a b => hv _ _) hne', mul_zero]

private lemma pfaffianList_bipartite {α R : Type} [CommRing R] (M : α → α → R) :
    ∀ {r : ℕ} (u v : Fin r → α),
      (∀ i j, M (u i) (u j) = 0) → (∀ i j, M (v i) (v j) = 0) →
      pfaffianList M (List.ofFn u ++ List.ofFn v) =
        (-1 : R) ^ (r * (r - 1) / 2) *
          Matrix.det (Matrix.of fun i j : Fin r => M (u i) (v j)) := by
  intro r
  induction r with
  | zero =>
    intro u v _ _
    simp [pfaffianList]
  | succ r ih =>
    intro u v hu hv
    let w : Fin ((r + r) + 2) → α := fun idx =>
      if h : idx.1 < r + 1 then u ⟨idx.1, h⟩ else v ⟨idx.1 - (r + 1), by omega⟩
    have hw : List.ofFn u ++ List.ofFn v = List.ofFn w := by
      rw [← list_ofFn_concatFn]
      apply List.ext_getElem
      · simp; omega
      · intro k hk1 hk2; simp only [List.getElem_ofFn, concatFn, w]
    rw [hw, pfaffianList_ofFn_succ_succ, Matrix.det_succ_row_zero, Finset.mul_sum]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin (r + r + 1) => r ≤ j.1)]
    have hzero :
        ∑ j ∈ Finset.univ.filter (fun j : Fin (r + r + 1) => ¬ r ≤ j.1),
          (-1 : R) ^ j.1 * M (w 0) (w j.succ) *
            pfaffianList M (List.ofFn (w ∘ Fin.succ ∘ j.succAbove)) = 0 := by
      apply Finset.sum_eq_zero; intro j hj
      have hlt : j.1 < r := Nat.lt_of_not_le (Finset.mem_filter.mp hj).2
      have hw0 : w 0 = u 0 := by simp [w]
      have hwj : w j.succ = u ⟨j.1 + 1, by omega⟩ := by
        simp only [w, Fin.val_succ, dif_pos (show j.1 + 1 < r + 1 by omega)]
      rw [hw0, hwj, hu, mul_zero, zero_mul]
    rw [hzero, add_zero]
    refine Finset.sum_bij
      (fun j hj => (⟨j.1 - r, by have := (Finset.mem_filter.mp hj).2; omega⟩ : Fin (r + 1)))
      (fun _ _ => Finset.mem_univ _)
      (fun j₁ hj₁ j₂ hj₂ h => by
        have h1 := (Finset.mem_filter.mp hj₁).2
        have h2 := (Finset.mem_filter.mp hj₂).2
        have hv' := congrArg Fin.val h; dsimp at hv'
        exact Fin.ext (by omega))
      (fun k _ => ⟨⟨r + k.1, by omega⟩, by simp, Fin.ext (by simp)⟩)
      ?_
    intro j hj
    have hge : r ≤ j.1 := (Finset.mem_filter.mp hj).2
    let k : Fin (r + 1) := ⟨j.1 - r, by omega⟩
    have hw0 : w 0 = u 0 := by simp [w]
    have hwj : w j.succ = v k := by
      simp only [w, Fin.val_succ, dif_neg (show ¬ j.1 + 1 < r + 1 by omega)]
      congr 1; apply Fin.ext; dsimp [k]; omega
    have herase : List.ofFn (w ∘ Fin.succ ∘ j.succAbove) =
        List.ofFn (u ∘ Fin.succ) ++ List.ofFn (v ∘ k.succAbove) := by
      apply List.ext_getElem
      · simp
      · intro idx hi1 hi2
        have hidx_lt : idx < r + r := by simpa using hi1
        have hsa_val : (j.succAbove ⟨idx, hidx_lt⟩).1 =
            if idx < j.1 then idx else idx + 1 := by
          simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
          split_ifs <;> simp
        simp only [List.getElem_ofFn, Function.comp_apply, w, Fin.val_succ]
        by_cases hlt : idx < r
        · have hja : (j.succAbove ⟨idx, hidx_lt⟩).1 = idx := by
            rw [hsa_val, if_pos (by omega)]
          rw [dif_pos (by omega), List.getElem_append_left (by simpa using hlt)]
          simp only [List.getElem_ofFn, Function.comp_apply]
          congr 1; apply Fin.ext; simp [hja]
        · have hge1 : ¬ (j.succAbove ⟨idx, hidx_lt⟩).1 + 1 < r + 1 := by
            rw [hsa_val]; split_ifs <;> omega
          rw [dif_neg hge1, List.getElem_append_right (by simpa using le_of_not_gt hlt)]
          simp only [List.getElem_ofFn, Function.comp_apply, List.length_ofFn]
          congr 1; apply Fin.ext
          have hsa2 : (k.succAbove ⟨idx - r, by omega⟩).1 =
              if idx - r < k.1 then idx - r else idx - r + 1 := by
            simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
            split_ifs <;> simp
          rw [hsa2]
          dsimp only [k]
          rw [hsa_val]
          split_ifs <;> omega
    rw [hw0, hwj, herase, ih (u ∘ Fin.succ) (v ∘ k.succAbove)
      (fun a b => hu _ _) (fun a b => hv _ _)]
    have hsub : (Matrix.of fun i j : Fin (r + 1) => M (u i) (v j)).submatrix Fin.succ k.succAbove =
        Matrix.of fun i j : Fin r => M (u i.succ) (v (k.succAbove j)) := by
      ext a b; rfl
    rw [hsub]
    have htri : (r + 1) * r / 2 = r + r * (r - 1) / 2 := by
      cases r with
      | zero => simp
      | succ m =>
        have h1 : (m + 2) * (m + 1) = 2 * (m + 1) + (m + 1) * m := by ring
        rw [h1, Nat.add_sub_cancel, Nat.mul_add_div (by omega)]
    have hexp : j.1 + r * (r - 1) / 2 = (r + 1) * r / 2 + k.1 := by
      dsimp [k]; omega
    simp only [Matrix.of_apply, Nat.add_sub_cancel]
    calc (-1 : R) ^ j.1 * M (u 0) (v k) *
          ((-1 : R) ^ (r * (r - 1) / 2) *
            Matrix.det (Matrix.of fun i j => M (u i.succ) (v (k.succAbove j))))
        = (-1 : R) ^ (j.1 + r * (r - 1) / 2) * M (u 0) (v k) *
            Matrix.det (Matrix.of fun i j => M (u i.succ) (v (k.succAbove j))) := by
          rw [pow_add]; ring
      _ = (-1 : R) ^ ((r + 1) * r / 2 + k.1) * M (u 0) (v k) *
            Matrix.det (Matrix.of fun i j => M (u i.succ) (v (k.succAbove j))) := by
          rw [hexp]
      _ = (-1 : R) ^ ((r + 1) * r / 2) *
            ((-1 : R) ^ k.1 * M (u 0) (v k) *
              Matrix.det (Matrix.of fun i j => M (u i.succ) (v (k.succAbove j)))) := by
          rw [pow_add]; ring

/-! ## Section 3a: Cauchy kernel, negative binomial power series, and Taylor identity -/

private lemma cauchyKernel_skew {K : Type} [Field K] (z w : K) (m n : ℕ) :
    cauchyKernel w z n m = - cauchyKernel z w m n := by
  unfold cauchyKernel
  by_cases h : z = w
  · subst h; simp
  · have h' : w ≠ z := Ne.symm h
    rw [if_neg h', if_neg h]
    have hsub : w - z = -(z - w) := by ring
    have hch : Nat.choose (n + m) n = Nat.choose (m + n) m := by
      rw [add_comm n m, Nat.choose_symm_add]
    rw [hsub, inv_neg, neg_pow ((z - w)⁻¹), hch, add_comm n m]
    have hsign : (-1 : K) ^ n * (-1 : K) ^ (m + n + 1) = - (-1 : K) ^ m := by
      rw [← pow_add]
      have hexp : n + (m + n + 1) = (m + 1) + 2 * n := by omega
      rw [hexp, pow_add, pow_mul, pow_succ]
      ring
    calc (-1 : K) ^ n * (Nat.choose (m + n) m : K) * ((-1 : K) ^ (m + n + 1) * (z - w)⁻¹ ^ (m + n + 1))
        = ((-1 : K) ^ n * (-1 : K) ^ (m + n + 1)) * (Nat.choose (m + n) m : K) * (z - w)⁻¹ ^ (m + n + 1) := by ring
      _ = - ((-1 : K) ^ m * (Nat.choose (m + n) m : K) * (z - w)⁻¹ ^ (m + n + 1)) := by
          rw [hsign]; ring

private lemma cauchyPairEntry_diag {K : Type} [Field K] {k : ℕ} (z : Fin k → K) (a : Fin k × ℕ) :
    cauchyPairEntry z a a = 0 := by
  simp [cauchyPairEntry]

private lemma cauchyPairEntry_skew {K : Type} [Field K] {k : ℕ} (z : Fin k → K)
    (a b : Fin k × ℕ) :
    cauchyPairEntry z b a = - cauchyPairEntry z a b := by
  unfold cauchyPairEntry
  by_cases h : a.1 = b.1
  · simp [h]
  · rw [if_neg (Ne.symm h), if_neg h, cauchyKernel_skew]

/-- Formal power series `(1 + u X)^{-(r+1)} = ∑_{k ≥ 0} (-1)^k C(r + k, r) u^k X^k`. -/
private def invOneAddPow {K : Type} [Field K] (u : K) (r : ℕ) : PowerSeries K :=
  PowerSeries.mk fun k => (-1 : K) ^ k * (Nat.choose (r + k) r : K) * u ^ k

private lemma one_add_mul_invOneAddPow_zero {K : Type} [Field K] (u : K) :
    (1 + PowerSeries.C u * PowerSeries.X) * invOneAddPow u 0 = 1 := by
  ext n
  rw [add_mul, one_mul, map_add]
  cases n with
  | zero =>
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul]
    simp [invOneAddPow]
  | succ n =>
    have hX : PowerSeries.coeff (n + 1) (PowerSeries.C u * PowerSeries.X * invOneAddPow u 0) =
        u * PowerSeries.coeff n (invOneAddPow u 0) := by
      rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
    rw [hX]
    simp only [invOneAddPow, PowerSeries.coeff_mk, PowerSeries.coeff_one,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.choose_zero_right,
      Nat.cast_one, mul_one, pow_succ]
    ring

private lemma one_add_mul_invOneAddPow_succ {K : Type} [Field K] (u : K) (r : ℕ) :
    (1 + PowerSeries.C u * PowerSeries.X) * invOneAddPow u (r + 1) = invOneAddPow u r := by
  ext n
  rw [add_mul, one_mul, map_add]
  cases n with
  | zero =>
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul]
    simp [invOneAddPow]
  | succ n =>
    have hX : PowerSeries.coeff (n + 1) (PowerSeries.C u * PowerSeries.X * invOneAddPow u (r + 1)) =
        u * PowerSeries.coeff n (invOneAddPow u (r + 1)) := by
      rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
    rw [hX]
    simp only [invOneAddPow, PowerSeries.coeff_mk]
    have hch : (Nat.choose (r + 1 + (n + 1)) (r + 1) : K) =
        (Nat.choose (r + 1 + n) r : K) + (Nat.choose (r + 1 + n) (r + 1) : K) := by
      have hnat : Nat.choose (r + 1 + (n + 1)) (r + 1) =
          Nat.choose (r + 1 + n) r + Nat.choose (r + 1 + n) (r + 1) := by
        rw [show r + 1 + (n + 1) = (r + 1 + n) + 1 by omega]
        exact Nat.choose_succ_succ (r + 1 + n) r
      rw [hnat, Nat.cast_add]
    have hidx : r + 1 + n = r + (n + 1) := by omega
    rw [hch, hidx, pow_succ, pow_succ]
    ring

private lemma one_add_pow_mul_invOneAddPow {K : Type} [Field K] (u : K) (r : ℕ) :
    (1 + PowerSeries.C u * PowerSeries.X) ^ (r + 1) * invOneAddPow u r = 1 := by
  induction r with
  | zero =>
    simpa using one_add_mul_invOneAddPow_zero u
  | succ r ih =>
    calc (1 + PowerSeries.C u * PowerSeries.X) ^ (r + 2) * invOneAddPow u (r + 1)
        = (1 + PowerSeries.C u * PowerSeries.X) ^ (r + 1) *
            ((1 + PowerSeries.C u * PowerSeries.X) * invOneAddPow u (r + 1)) := by
          rw [pow_succ, mul_assoc]
      _ = (1 + PowerSeries.C u * PowerSeries.X) ^ (r + 1) * invOneAddPow u r := by
          rw [one_add_mul_invOneAddPow_succ]
      _ = 1 := ih

/-- Scaled inter-cluster entry `w^{m+n+1} · (-1)^m C(m+n, m) (d + δ w)^{-(m+n+1)}` in `PowerSeries K`. -/
private def cauchyInterSeries {K : Type} [Field K] (d δ : K) (m n : ℕ) : PowerSeries K :=
  PowerSeries.C ((-1 : K) ^ m * (Nat.choose (m + n) m : K) * d⁻¹ ^ (m + n + 1)) *
    PowerSeries.X ^ (m + n + 1) * invOneAddPow (δ * d⁻¹) (m + n)

private lemma lin_pow_mul_cauchyInterSeries {K : Type} [Field K] {d : K} (hd : d ≠ 0)
    (δ : K) (m n : ℕ) :
    (PowerSeries.C d + PowerSeries.C δ * PowerSeries.X) ^ (m + n + 1) *
      cauchyInterSeries d δ m n =
      PowerSeries.C ((-1 : K) ^ m * (Nat.choose (m + n) m : K)) * PowerSeries.X ^ (m + n + 1) := by
  have hfac : PowerSeries.C d + PowerSeries.C δ * PowerSeries.X =
      PowerSeries.C d * (1 + PowerSeries.C (δ * d⁻¹) * PowerSeries.X) := by
    rw [mul_add, mul_one, ← mul_assoc, ← map_mul, mul_comm d (δ * d⁻¹), mul_assoc,
      inv_mul_cancel₀ hd, mul_one]
  unfold cauchyInterSeries
  rw [hfac, mul_pow]
  have hcd : PowerSeries.C d ^ (m + n + 1) * PowerSeries.C (d⁻¹ ^ (m + n + 1)) = 1 := by
    rw [← map_pow, ← map_mul, ← mul_pow, mul_inv_cancel₀ hd, one_pow, map_one]
  calc PowerSeries.C d ^ (m + n + 1) * (1 + PowerSeries.C (δ * d⁻¹) * PowerSeries.X) ^ (m + n + 1) *
        (PowerSeries.C ((-1 : K) ^ m * (Nat.choose (m + n) m : K) * d⁻¹ ^ (m + n + 1)) *
          PowerSeries.X ^ (m + n + 1) * invOneAddPow (δ * d⁻¹) (m + n))
      = (PowerSeries.C d ^ (m + n + 1) * PowerSeries.C (d⁻¹ ^ (m + n + 1))) *
        ((1 + PowerSeries.C (δ * d⁻¹) * PowerSeries.X) ^ (m + n + 1) *
          invOneAddPow (δ * d⁻¹) (m + n)) *
        (PowerSeries.C ((-1 : K) ^ m * (Nat.choose (m + n) m : K)) * PowerSeries.X ^ (m + n + 1)) := by
          simp only [map_mul]; ring
    _ = PowerSeries.C ((-1 : K) ^ m * (Nat.choose (m + n) m : K)) * PowerSeries.X ^ (m + n + 1) := by
          rw [hcd, one_add_pow_mul_invOneAddPow, one_mul, one_mul]

private lemma cauchyInterSeries_skew {K : Type} [Field K] (d δ : K) (m n : ℕ) :
    cauchyInterSeries (-d) (-δ) n m = - cauchyInterSeries d δ m n := by
  unfold cauchyInterSeries
  have hratio : (-δ) * (-d)⁻¹ = δ * d⁻¹ := by rw [inv_neg]; ring
  have hch : Nat.choose (n + m) n = Nat.choose (m + n) m := by
    rw [add_comm n m, Nat.choose_symm_add]
  rw [hratio, hch, add_comm n m, inv_neg, neg_pow d⁻¹]
  have hsign : (-1 : K) ^ n * (-1 : K) ^ (m + n + 1) = - (-1 : K) ^ m := by
    rw [← pow_add]
    have hexp : n + (m + n + 1) = (m + 1) + 2 * n := by omega
    rw [hexp, pow_add, pow_mul, pow_succ]
    ring
  have hC : PowerSeries.C ((-1 : K) ^ n * (Nat.choose (m + n) m : K) *
      ((-1 : K) ^ (m + n + 1) * d⁻¹ ^ (m + n + 1))) =
      - PowerSeries.C ((-1 : K) ^ m * (Nat.choose (m + n) m : K) * d⁻¹ ^ (m + n + 1)) := by
    rw [← map_neg]; congr 1
    calc (-1 : K) ^ n * (Nat.choose (m + n) m : K) * ((-1 : K) ^ (m + n + 1) * d⁻¹ ^ (m + n + 1))
        = ((-1 : K) ^ n * (-1 : K) ^ (m + n + 1)) * (Nat.choose (m + n) m : K) * d⁻¹ ^ (m + n + 1) := by ring
      _ = _ := by rw [hsign]; ring
  rw [hC]; ring

/-- Ring homomorphism `f(w) ↦ f(t²)` on `PowerSeries K`. -/
private def sqHom (K : Type) [Field K] : PowerSeries K →+* PowerSeries K where
  toFun f := PowerSeries.mk fun n => if n % 2 = 0 then PowerSeries.coeff (n / 2) f else 0
  map_one' := by
    ext n
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    cases n with
    | zero => simp
    | succ n =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      split_ifs with h1 h2
      · omega
      · rfl
      · rfl
  map_mul' f g := by
    ext n
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    by_cases hpar : n % 2 = 0
    · rw [if_pos hpar]
      obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
      rw [Nat.mul_div_cancel_left m (by omega)]
      symm
      rw [← Finset.sum_subset (s₁ := (Finset.antidiagonal m).image (fun p => (2 * p.1, 2 * p.2)))]
      · rw [Finset.sum_image]
        · apply Finset.sum_congr rfl
          intro p _
          have h21 : 2 * p.1 / 2 = p.1 := Nat.mul_div_cancel_left p.1 (by omega)
          have h22 : 2 * p.2 / 2 = p.2 := Nat.mul_div_cancel_left p.2 (by omega)
          simp only [Nat.mul_mod_right, ↓reduceIte, h21, h22]
        · intro p₁ _ p₂ _ h
          have h1 : 2 * p₁.1 = 2 * p₂.1 := congrArg Prod.fst h
          have h2 : 2 * p₁.2 = 2 * p₂.2 := congrArg Prod.snd h
          exact Prod.ext (by omega) (by omega)
      · intro q hq
        rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
        rw [Finset.mem_antidiagonal] at hp ⊢; omega
      · intro q hq hnot
        rw [Finset.mem_antidiagonal] at hq
        by_cases hq1 : q.1 % 2 = 0
        · exfalso; apply hnot
          refine Finset.mem_image.mpr ⟨(q.1 / 2, q.2 / 2), ?_, ?_⟩
          · rw [Finset.mem_antidiagonal]; omega
          · exact Prod.ext (by omega) (by omega)
        · rw [if_neg hq1, zero_mul]
    · rw [if_neg hpar]
      symm
      apply Finset.sum_eq_zero
      intro q hq
      rw [Finset.mem_antidiagonal] at hq
      by_cases hq1 : q.1 % 2 = 0
      · have hq2 : q.2 % 2 ≠ 0 := by omega
        rw [if_neg hq2, mul_zero]
      · rw [if_neg hq1, zero_mul]
  map_zero' := by ext n; simp
  map_add' f g := by
    ext n; simp only [PowerSeries.coeff_mk, map_add]; split_ifs <;> simp

private lemma sqHom_coeff_two_mul {K : Type} [Field K] (f : PowerSeries K) (n : ℕ) :
    PowerSeries.coeff (2 * n) (sqHom K f) = PowerSeries.coeff n f := by
  simp [sqHom]

private lemma sqHom_coeff_odd {K : Type} [Field K] (f : PowerSeries K) (n : ℕ) (h : n % 2 ≠ 0) :
    PowerSeries.coeff n (sqHom K f) = 0 := by
  simp [sqHom, h]

private lemma sqHom_C {K : Type} [Field K] (c : K) :
    sqHom K (PowerSeries.C c) = PowerSeries.C c := by
  ext n
  simp only [sqHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk,
    PowerSeries.coeff_C]
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    split_ifs with h1 h2
    · omega
    · rfl
    · rfl

private lemma choose_triple_id (m n a b : ℕ) :
    Nat.choose (m + a) m * Nat.choose (n + b) n * Nat.choose (m + n + a + b) (m + a) =
      Nat.choose (m + n + a + b) (m + n) * Nat.choose (m + n) m * Nat.choose (a + b) a := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show m ≤ m + a by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show n ≤ n + b by omega)
  have h3 := Nat.choose_mul_factorial_mul_factorial (show m + a ≤ m + n + a + b by omega)
  have h4 := Nat.choose_mul_factorial_mul_factorial (show m + n ≤ m + n + a + b by omega)
  have h5 := Nat.choose_mul_factorial_mul_factorial (show m ≤ m + n by omega)
  have h6 := Nat.choose_mul_factorial_mul_factorial (show a ≤ a + b by omega)
  rw [Nat.add_sub_cancel_left] at h1 h2 h5 h6
  rw [show m + n + a + b - (m + a) = n + b by omega] at h3
  rw [show m + n + a + b - (m + n) = a + b by omega] at h4
  have hpos : 0 < m.factorial * n.factorial * a.factorial * b.factorial *
      (m + a).factorial * (n + b).factorial * (m + n).factorial * (a + b).factorial := by
    positivity
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc Nat.choose (m + a) m * Nat.choose (n + b) n * Nat.choose (m + n + a + b) (m + a) *
        (m.factorial * n.factorial * a.factorial * b.factorial *
          (m + a).factorial * (n + b).factorial * (m + n).factorial * (a + b).factorial)
      = (Nat.choose (m + a) m * m.factorial * a.factorial) *
        (Nat.choose (n + b) n * n.factorial * b.factorial) *
        (Nat.choose (m + n + a + b) (m + a) * (m + a).factorial * (n + b).factorial) *
        ((m + n).factorial * (a + b).factorial) := by ring
    _ = (m + a).factorial * (n + b).factorial * (m + n + a + b).factorial *
        ((m + n).factorial * (a + b).factorial) := by rw [h1, h2, h3]
    _ = (Nat.choose (m + n + a + b) (m + n) * (m + n).factorial * (a + b).factorial) *
        (Nat.choose (m + n) m * m.factorial * n.factorial) *
        (Nat.choose (a + b) a * a.factorial * b.factorial) *
        ((m + a).factorial * (n + b).factorial) := by rw [h4, h5, h6]; ring
    _ = Nat.choose (m + n + a + b) (m + n) * Nat.choose (m + n) m * Nat.choose (a + b) a *
        (m.factorial * n.factorial * a.factorial * b.factorial *
          (m + a).factorial * (n + b).factorial * (m + n).factorial * (a + b).factorial) := by ring

private lemma cauchyInterSeries_coeff {K : Type} [Field K] (d δ : K) (m n q : ℕ) :
    PowerSeries.coeff q (cauchyInterSeries d δ m n) =
      if q < m + n + 1 then 0
      else
        let k := q - (m + n + 1)
        (-1 : K) ^ m * (Nat.choose (m + n) m : K) * (-1 : K) ^ k *
          (Nat.choose (m + n + k) (m + n) : K) * δ ^ k * d⁻¹ ^ q := by
  unfold cauchyInterSeries
  rw [mul_assoc, PowerSeries.coeff_C_mul]
  by_cases hlt : q < m + n + 1
  · rw [if_pos hlt]
    have h0 : PowerSeries.coeff q (PowerSeries.X ^ (m + n + 1) * invOneAddPow (δ * d⁻¹) (m + n)) = 0 := by
      rw [PowerSeries.coeff_X_pow_mul']
      rw [if_neg (by omega)]
    rw [h0, mul_zero]
  · rw [if_neg hlt, PowerSeries.coeff_X_pow_mul']
    simp only [not_lt.mp hlt, ↓reduceIte, invOneAddPow, PowerSeries.coeff_mk, mul_pow]
    have hq : (m + n + 1) + (q - (m + n + 1)) = q := by omega
    calc (-1 : K) ^ m * (Nat.choose (m + n) m : K) * d⁻¹ ^ (m + n + 1) *
          ((-1 : K) ^ (q - (m + n + 1)) * (Nat.choose (m + n + (q - (m + n + 1))) (m + n) : K) *
            (δ ^ (q - (m + n + 1)) * d⁻¹ ^ (q - (m + n + 1))))
        = (-1 : K) ^ m * (Nat.choose (m + n) m : K) * (-1 : K) ^ (q - (m + n + 1)) *
          (Nat.choose (m + n + (q - (m + n + 1))) (m + n) : K) * δ ^ (q - (m + n + 1)) *
          (d⁻¹ ^ (m + n + 1) * d⁻¹ ^ (q - (m + n + 1))) := by ring
      _ = _ := by
          rw [← pow_add, hq]

/-- Cauchy-Taylor bilinear identity in `PowerSeries K` truncated at `N` (exact on all `coeff r`, `r ≤ N`). -/
private lemma cauchyInterSeries_taylor_coeff {K : Type} [Field K]
    {p₁ p₂ : K} (hp : p₁ ≠ p₂) (a₁ a₂ : K) (m n N r : ℕ) (hr : r ≤ N) :
    PowerSeries.coeff r (sqHom K (cauchyInterSeries (p₁ - p₂) (a₁ - a₂) m n)) =
      PowerSeries.coeff r
        (∑ ℓ₁ : Fin (N + 1), ∑ ℓ₂ : Fin (N + 1),
          (PowerSeries.C ((Nat.choose ℓ₁.1 m : K) * a₁ ^ (ℓ₁.1 - m)) * PowerSeries.X ^ (2 * ℓ₁.1 + 1)) *
          (PowerSeries.C ((Nat.choose ℓ₂.1 n : K) * a₂ ^ (ℓ₂.1 - n)) * PowerSeries.X ^ (2 * ℓ₂.1 + 1)) *
          PowerSeries.C (cauchyKernel p₁ p₂ ℓ₁.1 ℓ₂.1)) := by
  have hterm : ∀ (ℓ₁ ℓ₂ : Fin (N + 1)),
      PowerSeries.coeff r
        ((PowerSeries.C ((Nat.choose ℓ₁.1 m : K) * a₁ ^ (ℓ₁.1 - m)) * PowerSeries.X ^ (2 * ℓ₁.1 + 1)) *
         (PowerSeries.C ((Nat.choose ℓ₂.1 n : K) * a₂ ^ (ℓ₂.1 - n)) * PowerSeries.X ^ (2 * ℓ₂.1 + 1)) *
         PowerSeries.C (cauchyKernel p₁ p₂ ℓ₁.1 ℓ₂.1)) =
      if r = 2 * (ℓ₁.1 + ℓ₂.1 + 1) then
        (Nat.choose ℓ₁.1 m : K) * a₁ ^ (ℓ₁.1 - m) *
          (Nat.choose ℓ₂.1 n : K) * a₂ ^ (ℓ₂.1 - n) * cauchyKernel p₁ p₂ ℓ₁.1 ℓ₂.1
      else 0 := by
    intro ℓ₁ ℓ₂
    have heq :
        (PowerSeries.C ((Nat.choose ℓ₁.1 m : K) * a₁ ^ (ℓ₁.1 - m)) * PowerSeries.X ^ (2 * ℓ₁.1 + 1)) *
        (PowerSeries.C ((Nat.choose ℓ₂.1 n : K) * a₂ ^ (ℓ₂.1 - n)) * PowerSeries.X ^ (2 * ℓ₂.1 + 1)) *
        PowerSeries.C (cauchyKernel p₁ p₂ ℓ₁.1 ℓ₂.1) =
        PowerSeries.C ((Nat.choose ℓ₁.1 m : K) * a₁ ^ (ℓ₁.1 - m) *
          (Nat.choose ℓ₂.1 n : K) * a₂ ^ (ℓ₂.1 - n) * cauchyKernel p₁ p₂ ℓ₁.1 ℓ₂.1) *
        PowerSeries.X ^ (2 * (ℓ₁.1 + ℓ₂.1 + 1)) := by
      have hpow : (PowerSeries.X : PowerSeries K) ^ (2 * ℓ₁.1 + 1) * PowerSeries.X ^ (2 * ℓ₂.1 + 1) =
          PowerSeries.X ^ (2 * (ℓ₁.1 + ℓ₂.1 + 1)) := by
        rw [← pow_add]; congr 1; omega
      simp only [map_mul]
      calc PowerSeries.C (Nat.choose ℓ₁.1 m : K) * PowerSeries.C (a₁ ^ (ℓ₁.1 - m)) *
              PowerSeries.X ^ (2 * ℓ₁.1 + 1) *
            (PowerSeries.C (Nat.choose ℓ₂.1 n : K) * PowerSeries.C (a₂ ^ (ℓ₂.1 - n)) *
              PowerSeries.X ^ (2 * ℓ₂.1 + 1)) *
            PowerSeries.C (cauchyKernel p₁ p₂ ℓ₁.1 ℓ₂.1)
          = PowerSeries.C (Nat.choose ℓ₁.1 m : K) * PowerSeries.C (a₁ ^ (ℓ₁.1 - m)) *
              PowerSeries.C (Nat.choose ℓ₂.1 n : K) * PowerSeries.C (a₂ ^ (ℓ₂.1 - n)) *
              PowerSeries.C (cauchyKernel p₁ p₂ ℓ₁.1 ℓ₂.1) *
              (PowerSeries.X ^ (2 * ℓ₁.1 + 1) * PowerSeries.X ^ (2 * ℓ₂.1 + 1)) := by ring
        _ = _ := by rw [hpow]
    rw [heq, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    split_ifs <;> simp
  rw [map_sum]
  simp_rw [map_sum, hterm]
  by_cases hpar : r % 2 = 0
  · obtain ⟨q, rfl⟩ : ∃ q, r = 2 * q := ⟨r / 2, by omega⟩
    rw [sqHom_coeff_two_mul, cauchyInterSeries_coeff]
    by_cases hlt : q < m + n + 1
    · rw [if_pos hlt]
      symm
      apply Finset.sum_eq_zero; intro ℓ₁ _
      apply Finset.sum_eq_zero; intro ℓ₂ _
      split_ifs with hq
      · have hsum : ℓ₁.1 + ℓ₂.1 + 1 = q := by omega
        by_cases h1 : ℓ₁.1 < m
        · rw [Nat.choose_eq_zero_of_lt h1]; simp
        · have h2 : ℓ₂.1 < n := by omega
          rw [Nat.choose_eq_zero_of_lt h2]; simp
      · rfl
    · rw [if_neg hlt]
      set k := q - (m + n + 1)
      have hqk : q = m + n + 1 + k := by omega
      -- Reindex nonzero pairs `(ℓ₁, ℓ₂)` by `a ∈ range (k + 1)` with `ℓ₁ = m + a, ℓ₂ = n + (k - a)`
      have hrhs :
          (∑ ℓ₁ : Fin (N + 1), ∑ ℓ₂ : Fin (N + 1),
            if 2 * q = 2 * (ℓ₁.1 + ℓ₂.1 + 1) then
              (Nat.choose ℓ₁.1 m : K) * a₁ ^ (ℓ₁.1 - m) *
                (Nat.choose ℓ₂.1 n : K) * a₂ ^ (ℓ₂.1 - n) * cauchyKernel p₁ p₂ ℓ₁.1 ℓ₂.1
            else 0) =
          ∑ a ∈ Finset.range (k + 1),
            (Nat.choose (m + a) m : K) * a₁ ^ a *
              (Nat.choose (n + (k - a)) n : K) * a₂ ^ (k - a) *
              cauchyKernel p₁ p₂ (m + a) (n + (k - a)) := by
        -- Collapse inner sum over `ℓ₂`
        have hinner : ∀ ℓ₁ : Fin (N + 1),
            (∑ ℓ₂ : Fin (N + 1),
              if 2 * q = 2 * (ℓ₁.1 + ℓ₂.1 + 1) then
                (Nat.choose ℓ₁.1 m : K) * a₁ ^ (ℓ₁.1 - m) *
                  (Nat.choose ℓ₂.1 n : K) * a₂ ^ (ℓ₂.1 - n) * cauchyKernel p₁ p₂ ℓ₁.1 ℓ₂.1
              else 0) =
            if m ≤ ℓ₁.1 ∧ ℓ₁.1 ≤ m + k then
              (Nat.choose ℓ₁.1 m : K) * a₁ ^ (ℓ₁.1 - m) *
                (Nat.choose (q - 1 - ℓ₁.1) n : K) * a₂ ^ (q - 1 - ℓ₁.1 - n) *
                cauchyKernel p₁ p₂ ℓ₁.1 (q - 1 - ℓ₁.1)
            else 0 := by
          intro ℓ₁
          by_cases hcond : m ≤ ℓ₁.1 ∧ ℓ₁.1 ≤ m + k
          · rw [if_pos hcond]
            have hℓ2_lt : q - 1 - ℓ₁.1 < N + 1 := by omega
            rw [Finset.sum_eq_single (⟨q - 1 - ℓ₁.1, hℓ2_lt⟩ : Fin (N + 1))]
            · dsimp only
              rw [if_pos (by omega)]
            · intro ℓ₂ _ hne
              rw [if_neg]
              intro heq
              exact hne (Fin.ext (by dsimp only; omega))
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [if_neg hcond]
            apply Finset.sum_eq_zero; intro ℓ₂ _
            split_ifs with heq
            · have hsum : ℓ₁.1 + ℓ₂.1 + 1 = q := by omega
              by_cases h1 : ℓ₁.1 < m
              · rw [Nat.choose_eq_zero_of_lt h1]; simp
              · have h2 : ℓ₂.1 < n := by omega
                rw [Nat.choose_eq_zero_of_lt h2]; simp
            · rfl
        simp_rw [hinner]
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun ℓ₁ _ => ℓ₁.1 - m) ?_ ?_ ?_ ?_
        · intro ℓ₁ hℓ₁
          have hc := (Finset.mem_filter.mp hℓ₁).2
          rw [Finset.mem_range]; omega
        · intro x₁ hx₁ x₂ hx₂ heq
          have hc1 := (Finset.mem_filter.mp hx₁).2
          have hc2 := (Finset.mem_filter.mp hx₂).2
          exact Fin.ext (by omega)
        · intro a ha
          have ha_le : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          have hma_lt : m + a < N + 1 := by omega
          refine ⟨⟨m + a, hma_lt⟩, ?_, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        · intro ℓ₁ hℓ₁
          have hc := (Finset.mem_filter.mp hℓ₁).2
          have h1 : m + (ℓ₁.1 - m) = ℓ₁.1 := by omega
          have h2 : n + (k - (ℓ₁.1 - m)) = q - 1 - ℓ₁.1 := by omega
          have h3 : q - 1 - ℓ₁.1 - n = k - (ℓ₁.1 - m) := by omega
          rw [h1, h2, h3]
      rw [hrhs]
      -- Apply the binomial triple identity and the binomial theorem for `(a₂ - a₁)^k`
      have hterm2 : ∀ a ∈ Finset.range (k + 1),
          (Nat.choose (m + a) m : K) * a₁ ^ a *
            (Nat.choose (n + (k - a)) n : K) * a₂ ^ (k - a) *
            cauchyKernel p₁ p₂ (m + a) (n + (k - a)) =
          ((-1 : K) ^ m * (Nat.choose (m + n) m : K) *
            (Nat.choose (m + n + k) (m + n) : K) * (p₁ - p₂)⁻¹ ^ q) *
            ((Nat.choose k a : K) * (-a₁) ^ a * a₂ ^ (k - a)) := by
        intro a ha
        have ha_le : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        unfold cauchyKernel
        rw [if_neg hp]
        have hsum1 : (m + a) + (n + (k - a)) = m + n + k := by omega
        have hsum2 : m + n + k + 1 = q := by omega
        have htri : (Nat.choose (m + a) m : K) * (Nat.choose (n + (k - a)) n : K) *
            (Nat.choose (m + n + k) (m + a) : K) =
            (Nat.choose (m + n + k) (m + n) : K) * (Nat.choose (m + n) m : K) *
              (Nat.choose k a : K) := by
          have hn := choose_triple_id m n a (k - a)
          rw [show a + (k - a) = k by omega, show m + n + a + (k - a) = m + n + k by omega] at hn
          have hn' := congrArg (Nat.cast (R := K)) hn
          simpa only [Nat.cast_mul] using hn'
        rw [hsum1, hsum2, pow_add (-1 : K) m a, neg_pow a₁ a]
        calc (Nat.choose (m + a) m : K) * a₁ ^ a *
              (Nat.choose (n + (k - a)) n : K) * a₂ ^ (k - a) *
              ((-1 : K) ^ m * (-1 : K) ^ a * (Nat.choose (m + n + k) (m + a) : K) *
                (p₁ - p₂)⁻¹ ^ q)
            = ((Nat.choose (m + a) m : K) * (Nat.choose (n + (k - a)) n : K) *
                (Nat.choose (m + n + k) (m + a) : K)) *
              ((-1 : K) ^ m * (p₁ - p₂)⁻¹ ^ q * ((-1 : K) ^ a * a₁ ^ a * a₂ ^ (k - a))) := by ring
          _ = ((Nat.choose (m + n + k) (m + n) : K) * (Nat.choose (m + n) m : K) *
                (Nat.choose k a : K)) *
              ((-1 : K) ^ m * (p₁ - p₂)⁻¹ ^ q * ((-1 : K) ^ a * a₁ ^ a * a₂ ^ (k - a))) := by
                rw [htri]
          _ = _ := by ring
      rw [Finset.sum_congr rfl hterm2, ← Finset.mul_sum]
      have hbinom : (∑ a ∈ Finset.range (k + 1), (Nat.choose k a : K) * (-a₁) ^ a * a₂ ^ (k - a)) =
          (-a₁ + a₂) ^ k := by
        rw [add_pow]
        apply Finset.sum_congr rfl; intro a _; ring
      have hnegpow : (-a₁ + a₂ : K) ^ k = (-1 : K) ^ k * (a₁ - a₂) ^ k := by
        rw [← mul_pow]; congr 1; ring
      rw [hbinom, hnegpow]
      ring
  · rw [sqHom_coeff_odd _ _ hpar]
    symm
    apply Finset.sum_eq_zero; intro ℓ₁ _
    apply Finset.sum_eq_zero; intro ℓ₂ _
    rw [if_neg (by omega)]

/-! ## Section 3b: Denominator-cleared Pfaffian polynomial `clearedPfaffian` -/

/-- Linear inter-cluster factor `(p (blk i₁) - p (blk i₂)) + (α i₁ - α i₂) X`. -/
private def linPoly {K : Type} [Field K] {k s : ℕ} (blk : Fin k → Fin s)
    (p : Fin s → K) (α : Fin k → K) (i₁ i₂ : Fin k) : Polynomial K :=
  Polynomial.C (p (blk i₁) - p (blk i₂)) + Polynomial.C (α i₁ - α i₂) * Polynomial.X

/-- Unordered inter-cluster site pairs `(i₁ < i₂, blk i₁ ≠ blk i₂)`. -/
private def interPairs {k s : ℕ} (blk : Fin k → Fin s) : Finset (Fin k × Fin k) :=
  Finset.univ.filter (fun x : Fin k × Fin k => x.1 < x.2 ∧ blk x.1 ≠ blk x.2)

/-- Common denominator polynomial `Qdeg m = ∏_{i₁ < i₂, blk i₁ ≠ blk i₂} linPoly(i₁, i₂)^m`. -/
private def Qdeg {K : Type} [Field K] {k s : ℕ} (blk : Fin k → Fin s)
    (p : Fin s → K) (α : Fin k → K) (m : ℕ) : Polynomial K :=
  ∏ x ∈ interPairs blk, (linPoly blk p α x.1 x.2) ^ m

private lemma Qdeg_zero {K : Type} [Field K] {k s : ℕ} (blk : Fin k → Fin s)
    (p : Fin s → K) (α : Fin k → K) :
    Qdeg blk p α 0 = 1 := by
  simp [Qdeg]

private lemma Qdeg_add {K : Type} [Field K] {k s : ℕ} (blk : Fin k → Fin s)
    (p : Fin s → K) (α : Fin k → K) (a b : ℕ) :
    Qdeg blk p α (a + b) = Qdeg blk p α a * Qdeg blk p α b := by
  simp only [Qdeg, pow_add, Finset.prod_mul_distrib]

private lemma Qdeg_eval_zero_ne_zero {K : Type} [Field K] {k s : ℕ} (blk : Fin k → Fin s)
    (p : Fin s → K) (hp : Function.Injective p) (α : Fin k → K) (m : ℕ) :
    (Qdeg blk p α m).eval 0 ≠ 0 := by
  unfold Qdeg
  rw [Polynomial.eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro x hx
  have hne : blk x.1 ≠ blk x.2 := (Finset.mem_filter.mp hx).2.2
  rw [Polynomial.eval_pow]
  apply pow_ne_zero
  simp only [linPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, mul_zero, add_zero]
  exact sub_ne_zero.mpr (fun heq => hne (hp heq))

private lemma Qdeg_eval_ne_zero {K : Type} [Field K] {k s : ℕ} (blk : Fin k → Fin s)
    (p : Fin s → K) (α : Fin k → K) (m : ℕ) (w : K)
    (hinj : Function.Injective (fun i : Fin k => p (blk i) + w * α i)) :
    (Qdeg blk p α m).eval w ≠ 0 := by
  unfold Qdeg
  rw [Polynomial.eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro x hx
  have hlt : x.1 < x.2 := (Finset.mem_filter.mp hx).2.1
  rw [Polynomial.eval_pow]
  apply pow_ne_zero
  simp only [linPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  have hrew : p (blk x.1) - p (blk x.2) + (α x.1 - α x.2) * w =
      (p (blk x.1) + w * α x.1) - (p (blk x.2) + w * α x.2) := by ring
  rw [hrew]
  exact sub_ne_zero.mpr (fun heq => ne_of_lt hlt (hinj heq))

/-- Scaled pairing matrix `M_w` in `PowerSeries K` (`A'` intra-cluster + `A''` inter-cluster). -/
private def scaledPairSeries {K : Type} [Field K] {k s : ℕ} (blk : Fin k → Fin s)
    (p : Fin s → K) (α : Fin k → K) (u v : Fin k × ℕ) : PowerSeries K :=
  if u.1 = v.1 then 0
  else if blk u.1 = blk v.1 then PowerSeries.C (cauchyKernel (α u.1) (α v.1) u.2 v.2)
  else cauchyInterSeries (p (blk u.1) - p (blk v.1)) (α u.1 - α v.1) u.2 v.2

private lemma scaledPairSeries_diag {K : Type} [Field K] {k s : ℕ} (blk : Fin k → Fin s)
    (p : Fin s → K) (α : Fin k → K) (u : Fin k × ℕ) :
    scaledPairSeries blk p α u u = 0 := by
  simp [scaledPairSeries]

private lemma scaledPairSeries_skew {K : Type} [Field K] {k s : ℕ} (blk : Fin k → Fin s)
    (p : Fin s → K) (α : Fin k → K) (u v : Fin k × ℕ) :
    scaledPairSeries blk p α v u = - scaledPairSeries blk p α u v := by
  unfold scaledPairSeries
  by_cases h1 : u.1 = v.1
  · simp [h1]
  · rw [if_neg (Ne.symm h1), if_neg h1]
    by_cases h2 : blk u.1 = blk v.1
    · rw [if_pos h2.symm, if_pos h2, cauchyKernel_skew, map_neg]
    · rw [if_neg (Ne.symm h2), if_neg h2,
        show p (blk v.1) - p (blk u.1) = -(p (blk u.1) - p (blk v.1)) by ring,
        show α v.1 - α u.1 = -(α u.1 - α v.1) by ring,
        cauchyInterSeries_skew]

/-- Polynomial entry `Qdeg (u.2 + v.2 + 1) * M_w u v` cleared of denominators. -/
private def clearedEntry {K : Type} [Field K] {k s : ℕ} (blk : Fin k → Fin s)
    (p : Fin s → K) (α : Fin k → K) (u v : Fin k × ℕ) : Polynomial K :=
  if u.1 = v.1 then 0
  else if blk u.1 = blk v.1 then
    Qdeg blk p α (u.2 + v.2 + 1) * Polynomial.C (cauchyKernel (α u.1) (α v.1) u.2 v.2)
  else
    let pair : Fin k × Fin k := if u.1 < v.1 then (u.1, v.1) else (v.1, u.1)
    let sgn : K := if u.1 < v.1 then 1 else (-1 : K) ^ (u.2 + v.2 + 1)
    (∏ x ∈ (interPairs blk).erase pair, (linPoly blk p α x.1 x.2) ^ (u.2 + v.2 + 1)) *
      Polynomial.C (sgn * (-1 : K) ^ u.2 * (Nat.choose (u.2 + v.2) u.2 : K)) *
      Polynomial.X ^ (u.2 + v.2 + 1)

/-- Denominator-cleared Pfaffian polynomial, built by the same recursion as `pfaffianList`. -/
private def clearedPfaffian {K : Type} [Field K] {k s : ℕ} (blk : Fin k → Fin s)
    (p : Fin s → K) (α : Fin k → K) : List (Fin k × ℕ) → Polynomial K
  | [] => 1
  | [_] => 0
  | a :: b :: rest =>
    let tail := b :: rest
    ∑ j : Fin tail.length,
      (-1 : Polynomial K) ^ j.1 * clearedEntry blk p α a (tail.get j) *
        clearedPfaffian blk p α (tail.eraseIdx j.1)
termination_by l => l.length
decreasing_by
  have hj := j.2
  simp only [List.length_eraseIdx, List.length_cons] at hj ⊢
  split_ifs <;> omega

/-- Half-energy of a vertex list `L`: `(∑ u ∈ L, (2 * u.2 + 1)) / 2`. -/
private def listEnergy {k : ℕ} (L : List (Fin k × ℕ)) : ℕ :=
  (L.map (fun u => 2 * u.2 + 1)).sum

private lemma listEnergy_odd_length {k : ℕ} (L : List (Fin k × ℕ)) :
    listEnergy L % 2 = L.length % 2 := by
  induction L with
  | nil => rfl
  | cons a rest ih =>
    simp only [listEnergy, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

private lemma listEnergy_cons_erase {k : ℕ} (a : Fin k × ℕ) (tail : List (Fin k × ℕ))
    (j : Fin tail.length) :
    listEnergy (a :: tail) =
      2 * (a.2 + (tail.get j).2 + 1) + listEnergy (tail.eraseIdx j.1) := by
  have htail : listEnergy tail = (2 * (tail.get j).2 + 1) + listEnergy (tail.eraseIdx j.1) := by
    unfold listEnergy
    induction tail with
    | nil => exact Fin.elim0 j
    | cons x xs ih =>
      refine Fin.cases ?_ ?_ j
      · simp
      · intro j'
        simp only [List.map_cons, List.sum_cons, List.get_eq_getElem, Fin.val_succ,
          List.getElem_cons_succ, List.eraseIdx_cons_succ]
        have := ih j'
        simp only [List.get_eq_getElem] at this
        omega
  unfold listEnergy at htail ⊢
  simp only [List.map_cons, List.sum_cons]
  omega

private lemma Qdeg_split_pair {K : Type} [Field K] {k s : ℕ} (blk : Fin k → Fin s)
    (p : Fin s → K) (α : Fin k → K) {u v : Fin k × ℕ} (hblk : blk u.1 ≠ blk v.1) (m : ℕ) :
    let pair : Fin k × Fin k := if u.1 < v.1 then (u.1, v.1) else (v.1, u.1)
    let sgn : K := if u.1 < v.1 then 1 else (-1 : K) ^ m
    Qdeg blk p α m =
      (∏ x ∈ (interPairs blk).erase pair, (linPoly blk p α x.1 x.2) ^ m) *
        (Polynomial.C sgn * (linPoly blk p α u.1 v.1) ^ m) := by
  dsimp only
  have hne : u.1 ≠ v.1 := fun h => hblk (congrArg blk h)
  by_cases hlt : u.1 < v.1
  · rw [if_pos hlt, if_pos hlt, map_one, one_mul]
    have hmem : (u.1, v.1) ∈ interPairs blk := by simp [interPairs, hlt, hblk]
    unfold Qdeg
    rw [mul_comm, Finset.mul_prod_erase (interPairs blk) (fun x => (linPoly blk p α x.1 x.2) ^ m) hmem]
  · rw [if_neg hlt, if_neg hlt]
    have hgt : v.1 < u.1 := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne)
    have hmem : (v.1, u.1) ∈ interPairs blk := by simp [interPairs, hgt, Ne.symm hblk]
    have hneg : linPoly blk p α v.1 u.1 = - linPoly blk p α u.1 v.1 := by
      unfold linPoly
      rw [show p (blk v.1) - p (blk u.1) = -(p (blk u.1) - p (blk v.1)) by ring,
        show α v.1 - α u.1 = -(α u.1 - α v.1) by ring, map_neg, map_neg]
      ring
    unfold Qdeg
    rw [← Finset.mul_prod_erase _ _ hmem, hneg, neg_pow,
      show (-1 : Polynomial K) ^ m = Polynomial.C ((-1 : K) ^ m) by simp]
    ring

private lemma clearedEntry_toPowerSeries {K : Type} [Field K] {k s : ℕ} (blk : Fin k → Fin s)
    (p : Fin s → K) (hp : Function.Injective p) (α : Fin k → K) (u v : Fin k × ℕ) :
    (clearedEntry blk p α u v : PowerSeries K) =
      (Qdeg blk p α (u.2 + v.2 + 1) : PowerSeries K) * scaledPairSeries blk p α u v := by
  unfold clearedEntry scaledPairSeries
  by_cases h1 : u.1 = v.1
  · simp [h1]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : blk u.1 = blk v.1
    · rw [if_pos h2, if_pos h2]
      simp [Polynomial.coe_mul, Polynomial.coe_C]
    · rw [if_neg h2, if_neg h2]
      have hsplit := Qdeg_split_pair blk p α h2 (u.2 + v.2 + 1)
      dsimp only at hsplit
      rw [hsplit]
      have hd : p (blk u.1) - p (blk v.1) ≠ 0 :=
        sub_ne_zero.mpr (fun heq => h2 (hp heq))
      have hlin : (linPoly blk p α u.1 v.1 : PowerSeries K) =
          PowerSeries.C (p (blk u.1) - p (blk v.1)) +
            PowerSeries.C (α u.1 - α v.1) * PowerSeries.X := by
        simp [linPoly, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]
      have hmul := lin_pow_mul_cauchyInterSeries hd (α u.1 - α v.1) u.2 v.2
      simp only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_X, hlin]
      calc (↑(∏ x ∈ (interPairs blk).erase (if u.1 < v.1 then (u.1, v.1) else (v.1, u.1)),
              linPoly blk p α x.1 x.2 ^ (u.2 + v.2 + 1)) : PowerSeries K) *
            PowerSeries.C ((if u.1 < v.1 then 1 else (-1 : K) ^ (u.2 + v.2 + 1)) *
              (-1 : K) ^ u.2 * (Nat.choose (u.2 + v.2) u.2 : K)) *
            PowerSeries.X ^ (u.2 + v.2 + 1)
          = (↑(∏ x ∈ (interPairs blk).erase (if u.1 < v.1 then (u.1, v.1) else (v.1, u.1)),
              linPoly blk p α x.1 x.2 ^ (u.2 + v.2 + 1)) : PowerSeries K) *
            PowerSeries.C (if u.1 < v.1 then 1 else (-1 : K) ^ (u.2 + v.2 + 1)) *
            (PowerSeries.C ((-1 : K) ^ u.2 * (Nat.choose (u.2 + v.2) u.2 : K)) *
              PowerSeries.X ^ (u.2 + v.2 + 1)) := by
              rw [mul_assoc (if u.1 < v.1 then (1 : K) else (-1 : K) ^ (u.2 + v.2 + 1)), map_mul]
              ring
        _ = (↑(∏ x ∈ (interPairs blk).erase (if u.1 < v.1 then (u.1, v.1) else (v.1, u.1)),
              linPoly blk p α x.1 x.2 ^ (u.2 + v.2 + 1)) : PowerSeries K) *
            (PowerSeries.C (if u.1 < v.1 then 1 else (-1 : K) ^ (u.2 + v.2 + 1)) *
              (PowerSeries.C (p (blk u.1) - p (blk v.1)) +
                PowerSeries.C (α u.1 - α v.1) * PowerSeries.X) ^ (u.2 + v.2 + 1)) *
            cauchyInterSeries (p (blk u.1) - p (blk v.1)) (α u.1 - α v.1) u.2 v.2 := by
              rw [← hmul]; ring

private lemma clearedPfaffian_odd_length {K : Type} [Field K] {k s : ℕ} (blk : Fin k → Fin s)
    (p : Fin s → K) (α : Fin k → K) :
    ∀ (L : List (Fin k × ℕ)), Odd L.length → clearedPfaffian blk p α L = 0 := by
  intro L
  induction hn : L.length using Nat.strong_induction_on generalizing L with
  | _ n ih =>
    intro hodd
    match L with
    | [] => simp at hn; subst hn; exact absurd hodd (by decide)
    | [_] => simp [clearedPfaffian]
    | a :: b :: rest =>
      rw [clearedPfaffian]
      apply Finset.sum_eq_zero; intro j _
      have hlt : ((b :: rest).eraseIdx j.1).length < n := by
        rw [List.length_eraseIdx, if_pos j.2, ← hn]; simp
      have hodd' : Odd ((b :: rest).eraseIdx j.1).length := by
        rw [List.length_eraseIdx, if_pos j.2]
        have hodd2 : Odd (rest.length + 2) := by
          have : (a :: b :: rest).length = rest.length + 2 := rfl
          rw [← this, hn]; exact hodd
        rcases hodd2 with ⟨r, hr⟩
        exact ⟨r - 1, by simp only [List.length_cons, Nat.add_sub_cancel]; omega⟩
      rw [ih _ hlt _ rfl hodd', mul_zero]

private lemma clearedPfaffian_toPowerSeries {K : Type} [Field K] {k s : ℕ} (blk : Fin k → Fin s)
    (p : Fin s → K) (hp : Function.Injective p) (α : Fin k → K) :
    ∀ (L : List (Fin k × ℕ)),
      (clearedPfaffian blk p α L : PowerSeries K) =
        (Qdeg blk p α (listEnergy L / 2) : PowerSeries K) *
          pfaffianList (scaledPairSeries blk p α) L := by
  intro L
  induction hn : L.length using Nat.strong_induction_on generalizing L with
  | _ n ih =>
    by_cases hodd : Odd L.length
    · rw [pfaffianList_odd_length _ L hodd, clearedPfaffian_odd_length blk p α L hodd,
        mul_zero, Polynomial.coe_zero]
    · have heven_len : L.length % 2 = 0 := by
        rcases Nat.even_or_odd L.length with ⟨r, hr⟩ | ho
        · omega
        · exact absurd ho hodd
      match L with
      | [] => simp [clearedPfaffian, pfaffianList, listEnergy, Qdeg_zero]
      | [_] => simp at heven_len
      | a :: b :: rest =>
        simp only [clearedPfaffian, pfaffianList, Finset.mul_sum]
        rw [show (↑(∑ j : Fin (b :: rest).length,
            (-1 : Polynomial K) ^ j.1 * clearedEntry blk p α a ((b :: rest).get j) *
              clearedPfaffian blk p α ((b :: rest).eraseIdx j.1)) : PowerSeries K) =
          Polynomial.coeToPowerSeries.ringHom (∑ j : Fin (b :: rest).length,
            (-1 : Polynomial K) ^ j.1 * clearedEntry blk p α a ((b :: rest).get j) *
              clearedPfaffian blk p α ((b :: rest).eraseIdx j.1)) from rfl,
          map_sum]
        apply Finset.sum_congr rfl
        intro j _
        simp only [map_mul, map_pow, map_neg, map_one]
        change (-1 : PowerSeries K) ^ j.1 * (clearedEntry blk p α a ((b :: rest).get j) : PowerSeries K) *
          (clearedPfaffian blk p α ((b :: rest).eraseIdx j.1) : PowerSeries K) = _
        have hlt : ((b :: rest).eraseIdx j.1).length < n := by
          rw [List.length_eraseIdx, if_pos j.2, ← hn]; simp
        have hih := ih _ hlt _ rfl
        have henergy := listEnergy_cons_erase a (b :: rest) j
        have heven_tail : listEnergy ((b :: rest).eraseIdx j.1) % 2 = 0 := by
          rw [listEnergy_odd_length, List.length_eraseIdx, if_pos j.2]
          simp only [List.length_cons] at heven_len ⊢; omega
        have hdiv : listEnergy (a :: b :: rest) / 2 =
            (a.2 + ((b :: rest).get j).2 + 1) + listEnergy ((b :: rest).eraseIdx j.1) / 2 := by
          omega
        rw [hdiv, Qdeg_add, Polynomial.coe_mul, hih, clearedEntry_toPowerSeries blk p hp α]
        ring

private lemma clearedEntry_ratFunc {K : Type} [Field K] {k s : ℕ} (blk : Fin k → Fin s)
    (p : Fin s → K) (hp : Function.Injective p) (α : Fin k → K)
    (hα : ∀ i i' : Fin k, blk i = blk i' → i ≠ i' → α i ≠ α i') (u v : Fin k × ℕ) :
    algebraMap (Polynomial K) (RatFunc K) (clearedEntry blk p α u v) =
      algebraMap (Polynomial K) (RatFunc K) (Qdeg blk p α (u.2 + v.2 + 1)) *
        RatFunc.X ^ (u.2 + v.2 + 1) *
        cauchyPairEntry (fun i : Fin k => RatFunc.C (p (blk i)) + RatFunc.X * RatFunc.C (α i)) u v := by
  unfold clearedEntry cauchyPairEntry
  by_cases h1 : u.1 = v.1
  · simp [h1]
  · rw [if_neg h1, if_neg h1]
    set z_rat : Fin k → RatFunc K := fun i => RatFunc.C (p (blk i)) + RatFunc.X * RatFunc.C (α i)
    have hXne : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
    by_cases h2 : blk u.1 = blk v.1
    · rw [if_pos h2]
      have hαne : α u.1 ≠ α v.1 := hα u.1 v.1 h2 h1
      have hdiff : z_rat u.1 - z_rat v.1 = RatFunc.X * RatFunc.C (α u.1 - α v.1) := by
        simp only [z_rat, h2, map_sub]; ring
      have hzne : z_rat u.1 ≠ z_rat v.1 := by
        intro heq
        have h0 : z_rat u.1 - z_rat v.1 = 0 := sub_eq_zero.mpr heq
        rw [hdiff, mul_eq_zero] at h0
        rcases h0 with hX0 | hC0
        · exact hXne hX0
        · exact sub_ne_zero.mpr hαne ((map_eq_zero_iff (RatFunc.C : K →+* RatFunc K) (RingHom.injective _)).mp hC0)
      unfold cauchyKernel
      rw [if_neg hzne, if_neg hαne, hdiff, mul_inv, mul_pow]
      have hcancel : (RatFunc.X : RatFunc K) ^ (u.2 + v.2 + 1) *
          (RatFunc.X : RatFunc K)⁻¹ ^ (u.2 + v.2 + 1) = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hXne, one_pow]
      rw [map_mul]
      have hCeq : algebraMap (Polynomial K) (RatFunc K)
          (Polynomial.C ((-1 : K) ^ u.2 * (Nat.choose (u.2 + v.2) u.2 : K) *
            (α u.1 - α v.1)⁻¹ ^ (u.2 + v.2 + 1))) =
          (-1 : RatFunc K) ^ u.2 * (Nat.choose (u.2 + v.2) u.2 : RatFunc K) *
            (RatFunc.C (α u.1 - α v.1))⁻¹ ^ (u.2 + v.2 + 1) := by
        rw [RatFunc.algebraMap_C, map_mul, map_mul, map_pow, map_neg, map_one, map_natCast,
          map_pow, map_inv₀]
      rw [hCeq]
      calc algebraMap (Polynomial K) (RatFunc K) (Qdeg blk p α (u.2 + v.2 + 1)) *
            ((-1 : RatFunc K) ^ u.2 * (Nat.choose (u.2 + v.2) u.2 : RatFunc K) *
              (RatFunc.C (α u.1 - α v.1))⁻¹ ^ (u.2 + v.2 + 1))
          = algebraMap (Polynomial K) (RatFunc K) (Qdeg blk p α (u.2 + v.2 + 1)) *
            ((RatFunc.X : RatFunc K) ^ (u.2 + v.2 + 1) * (RatFunc.X : RatFunc K)⁻¹ ^ (u.2 + v.2 + 1)) *
            ((-1 : RatFunc K) ^ u.2 * (Nat.choose (u.2 + v.2) u.2 : RatFunc K) *
              (RatFunc.C (α u.1 - α v.1))⁻¹ ^ (u.2 + v.2 + 1)) := by
              rw [hcancel, mul_one]
        _ = _ := by ring
    · rw [if_neg h2]
      have hlin_rat : algebraMap (Polynomial K) (RatFunc K) (linPoly blk p α u.1 v.1) =
          z_rat u.1 - z_rat v.1 := by
        simp only [linPoly, z_rat, map_add, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
          map_sub]
        ring
      have hlin_ne : linPoly blk p α u.1 v.1 ≠ 0 := by
        intro heq
        have h0 : (linPoly blk p α u.1 v.1).eval 0 = 0 := by rw [heq]; simp
        simp only [linPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, mul_zero, add_zero] at h0
        exact h2 (hp (sub_eq_zero.mp h0))
      have hzne : z_rat u.1 ≠ z_rat v.1 := by
        intro heq
        have h0 : algebraMap (Polynomial K) (RatFunc K) (linPoly blk p α u.1 v.1) = 0 := by
          rw [hlin_rat, heq, sub_self]
        exact hlin_ne ((IsFractionRing.injective (Polynomial K) (RatFunc K)) (by simpa using h0))
      have hsplit := Qdeg_split_pair blk p α h2 (u.2 + v.2 + 1)
      dsimp only at hsplit
      rw [hsplit]
      unfold cauchyKernel
      rw [if_neg hzne, ← hlin_rat]
      have hdiff_ne : algebraMap (Polynomial K) (RatFunc K) (linPoly blk p α u.1 v.1) ≠ 0 := by
        rw [hlin_rat]; exact sub_ne_zero.mpr hzne
      have hcancel : (algebraMap (Polynomial K) (RatFunc K) (linPoly blk p α u.1 v.1)) ^ (u.2 + v.2 + 1) *
          (algebraMap (Polynomial K) (RatFunc K) (linPoly blk p α u.1 v.1))⁻¹ ^ (u.2 + v.2 + 1) = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hdiff_ne, one_pow]
      simp only [map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X, map_neg, map_one,
        map_natCast]
      calc algebraMap (Polynomial K) (RatFunc K)
              (∏ x ∈ (interPairs blk).erase (if u.1 < v.1 then (u.1, v.1) else (v.1, u.1)),
                linPoly blk p α x.1 x.2 ^ (u.2 + v.2 + 1)) *
            (RatFunc.C (if u.1 < v.1 then 1 else (-1 : K) ^ (u.2 + v.2 + 1)) *
              (-1 : RatFunc K) ^ u.2 * (Nat.choose (u.2 + v.2) u.2 : RatFunc K)) *
            RatFunc.X ^ (u.2 + v.2 + 1)
          = algebraMap (Polynomial K) (RatFunc K)
              (∏ x ∈ (interPairs blk).erase (if u.1 < v.1 then (u.1, v.1) else (v.1, u.1)),
                linPoly blk p α x.1 x.2 ^ (u.2 + v.2 + 1)) *
            RatFunc.C (if u.1 < v.1 then 1 else (-1 : K) ^ (u.2 + v.2 + 1)) *
            ((algebraMap (Polynomial K) (RatFunc K) (linPoly blk p α u.1 v.1)) ^ (u.2 + v.2 + 1) *
              (algebraMap (Polynomial K) (RatFunc K) (linPoly blk p α u.1 v.1))⁻¹ ^ (u.2 + v.2 + 1)) *
            (RatFunc.X ^ (u.2 + v.2 + 1) * (-1 : RatFunc K) ^ u.2 *
              (Nat.choose (u.2 + v.2) u.2 : RatFunc K)) := by
              rw [hcancel, mul_one]; ring
        _ = _ := by ring

private lemma clearedPfaffian_ratFunc {K : Type} [Field K] {k s : ℕ} (blk : Fin k → Fin s)
    (p : Fin s → K) (hp : Function.Injective p) (α : Fin k → K)
    (hα : ∀ i i' : Fin k, blk i = blk i' → i ≠ i' → α i ≠ α i') :
    ∀ (L : List (Fin k × ℕ)),
      algebraMap (Polynomial K) (RatFunc K) (clearedPfaffian blk p α L) =
        algebraMap (Polynomial K) (RatFunc K) (Qdeg blk p α (listEnergy L / 2)) *
          RatFunc.X ^ (listEnergy L / 2) *
          pfaffianList
            (cauchyPairEntry (fun i : Fin k => RatFunc.C (p (blk i)) + RatFunc.X * RatFunc.C (α i))) L := by
  intro L
  induction hn : L.length using Nat.strong_induction_on generalizing L with
  | _ n ih =>
    by_cases hodd : Odd L.length
    · have hzero_pf : pfaffianList
          (cauchyPairEntry (fun i : Fin k => RatFunc.C (p (blk i)) + RatFunc.X * RatFunc.C (α i))) L = 0 :=
        pfaffianList_odd_length _ L hodd
      have hzero_cl : clearedPfaffian blk p α L = 0 := by
        have hps := clearedPfaffian_toPowerSeries blk p hp α L
        rw [pfaffianList_odd_length _ L hodd, mul_zero] at hps
        ext m
        have := congrArg (PowerSeries.coeff m) hps
        simpa using this
      rw [hzero_pf, hzero_cl, map_zero, mul_zero]
    · have heven_len : L.length % 2 = 0 := by
        rcases Nat.even_or_odd L.length with ⟨r, hr⟩ | ho
        · omega
        · exact absurd ho hodd
      match L with
      | [] => simp [clearedPfaffian, pfaffianList, listEnergy, Qdeg_zero]
      | [_] => simp at heven_len
      | a :: b :: rest =>
        simp only [clearedPfaffian, pfaffianList, map_sum, map_mul, map_pow, map_neg, map_one,
          Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        have hlt : ((b :: rest).eraseIdx j.1).length < n := by
          rw [List.length_eraseIdx, if_pos j.2, ← hn]; simp
        have hih := ih _ hlt _ rfl
        have henergy := listEnergy_cons_erase a (b :: rest) j
        have heven_tail : listEnergy ((b :: rest).eraseIdx j.1) % 2 = 0 := by
          rw [listEnergy_odd_length, List.length_eraseIdx, if_pos j.2]
          simp only [List.length_cons] at heven_len ⊢; omega
        have hdiv : listEnergy (a :: b :: rest) / 2 =
            (a.2 + ((b :: rest).get j).2 + 1) + listEnergy ((b :: rest).eraseIdx j.1) / 2 := by
          omega
        rw [hdiv, Qdeg_add, pow_add, map_mul, hih, clearedEntry_ratFunc blk p hp α hα]
        ring

private lemma clearedEntry_eval {K : Type} [Field K] {k s : ℕ} (blk : Fin k → Fin s)
    (p : Fin s → K) (α : Fin k → K) (w : K)
    (hinj : Function.Injective (fun i : Fin k => p (blk i) + w * α i)) (u v : Fin k × ℕ) :
    (clearedEntry blk p α u v).eval w =
      (Qdeg blk p α (u.2 + v.2 + 1)).eval w * w ^ (u.2 + v.2 + 1) *
        cauchyPairEntry (fun i : Fin k => p (blk i) + w * α i) u v := by
  unfold clearedEntry cauchyPairEntry
  by_cases h1 : u.1 = v.1
  · simp [h1]
  · rw [if_neg h1, if_neg h1]
    set z : Fin k → K := fun i => p (blk i) + w * α i
    have hzne : z u.1 ≠ z v.1 := fun heq => h1 (hinj heq)
    by_cases h2 : blk u.1 = blk v.1
    · rw [if_pos h2]
      have hdiff : z u.1 - z v.1 = w * (α u.1 - α v.1) := by
        simp only [z, h2]; ring
      have hwne : w ≠ 0 := by
        intro hw0; rw [hw0, zero_mul] at hdiff; exact sub_ne_zero.mpr hzne hdiff
      have hαne : α u.1 ≠ α v.1 := by
        intro hα0; rw [hα0, sub_self, mul_zero] at hdiff; exact sub_ne_zero.mpr hzne hdiff
      unfold cauchyKernel
      rw [if_neg hzne, if_neg hαne, hdiff, mul_inv, mul_pow, Polynomial.eval_mul, Polynomial.eval_C]
      have hcancel : w ^ (u.2 + v.2 + 1) * w⁻¹ ^ (u.2 + v.2 + 1) = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hwne, one_pow]
      calc (Qdeg blk p α (u.2 + v.2 + 1)).eval w *
            ((-1 : K) ^ u.2 * (Nat.choose (u.2 + v.2) u.2 : K) *
              (α u.1 - α v.1)⁻¹ ^ (u.2 + v.2 + 1))
          = (Qdeg blk p α (u.2 + v.2 + 1)).eval w *
            (w ^ (u.2 + v.2 + 1) * w⁻¹ ^ (u.2 + v.2 + 1)) *
            ((-1 : K) ^ u.2 * (Nat.choose (u.2 + v.2) u.2 : K) *
              (α u.1 - α v.1)⁻¹ ^ (u.2 + v.2 + 1)) := by rw [hcancel, mul_one]
        _ = _ := by ring
    · rw [if_neg h2]
      have hsplit := Qdeg_split_pair blk p α h2 (u.2 + v.2 + 1)
      dsimp only at hsplit
      rw [hsplit]
      have hlin_eval : (linPoly blk p α u.1 v.1).eval w = z u.1 - z v.1 := by
        simp only [linPoly, z, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X]
        ring
      unfold cauchyKernel
      rw [if_neg hzne]
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
        hlin_eval]
      have hdiff_ne : z u.1 - z v.1 ≠ 0 := sub_ne_zero.mpr hzne
      have hcancel : (z u.1 - z v.1) ^ (u.2 + v.2 + 1) * (z u.1 - z v.1)⁻¹ ^ (u.2 + v.2 + 1) = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hdiff_ne, one_pow]
      calc (∏ x ∈ (interPairs blk).erase (if u.1 < v.1 then (u.1, v.1) else (v.1, u.1)),
              linPoly blk p α x.1 x.2 ^ (u.2 + v.2 + 1)).eval w *
            ((if u.1 < v.1 then 1 else (-1 : K) ^ (u.2 + v.2 + 1)) *
              (-1 : K) ^ u.2 * (Nat.choose (u.2 + v.2) u.2 : K)) *
            w ^ (u.2 + v.2 + 1)
          = (∏ x ∈ (interPairs blk).erase (if u.1 < v.1 then (u.1, v.1) else (v.1, u.1)),
              linPoly blk p α x.1 x.2 ^ (u.2 + v.2 + 1)).eval w *
            (if u.1 < v.1 then 1 else (-1 : K) ^ (u.2 + v.2 + 1)) *
            ((z u.1 - z v.1) ^ (u.2 + v.2 + 1) * (z u.1 - z v.1)⁻¹ ^ (u.2 + v.2 + 1)) *
            (w ^ (u.2 + v.2 + 1) * (-1 : K) ^ u.2 * (Nat.choose (u.2 + v.2) u.2 : K)) := by
              rw [hcancel, mul_one]; ring
        _ = _ := by ring

private lemma clearedPfaffian_eval {K : Type} [Field K] {k s : ℕ} (blk : Fin k → Fin s)
    (p : Fin s → K) (hp : Function.Injective p) (α : Fin k → K) (w : K)
    (hinj : Function.Injective (fun i : Fin k => p (blk i) + w * α i)) :
    ∀ (L : List (Fin k × ℕ)),
      (clearedPfaffian blk p α L).eval w =
        (Qdeg blk p α (listEnergy L / 2)).eval w * w ^ (listEnergy L / 2) *
          pfaffianList (cauchyPairEntry (fun i : Fin k => p (blk i) + w * α i)) L := by
  intro L
  induction hn : L.length using Nat.strong_induction_on generalizing L with
  | _ n ih =>
    by_cases hodd : Odd L.length
    · have hzero_pf : pfaffianList (cauchyPairEntry (fun i : Fin k => p (blk i) + w * α i)) L = 0 :=
        pfaffianList_odd_length _ L hodd
      have hzero_cl : clearedPfaffian blk p α L = 0 := by
        have hps := clearedPfaffian_toPowerSeries blk p hp α L
        rw [pfaffianList_odd_length _ L hodd, mul_zero] at hps
        ext m
        have := congrArg (PowerSeries.coeff m) hps
        simpa using this
      rw [hzero_pf, hzero_cl, Polynomial.eval_zero, mul_zero]
    · have heven_len : L.length % 2 = 0 := by
        rcases Nat.even_or_odd L.length with ⟨r, hr⟩ | ho
        · omega
        · exact absurd ho hodd
      match L with
      | [] => simp [clearedPfaffian, pfaffianList, listEnergy, Qdeg_zero]
      | [_] => simp at heven_len
      | a :: b :: rest =>
        simp only [clearedPfaffian, pfaffianList, Polynomial.eval_finsetSum, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        have hlt : ((b :: rest).eraseIdx j.1).length < n := by
          rw [List.length_eraseIdx, if_pos j.2, ← hn]; simp
        have hih := ih _ hlt _ rfl
        have henergy := listEnergy_cons_erase a (b :: rest) j
        have heven_tail : listEnergy ((b :: rest).eraseIdx j.1) % 2 = 0 := by
          rw [listEnergy_odd_length, List.length_eraseIdx, if_pos j.2]
          simp only [List.length_cons] at heven_len ⊢; omega
        have hdiv : listEnergy (a :: b :: rest) / 2 =
            (a.2 + ((b :: rest).get j).2 + 1) + listEnergy ((b :: rest).eraseIdx j.1) / 2 := by
          omega
        rw [hdiv, Qdeg_add, pow_add, Polynomial.eval_mul, hih, clearedEntry_eval blk p α w hinj]
        ring

private lemma list_sum_flatMap {α : Type} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).sum = (l.map (fun x => (f x).sum)).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, List.sum_append, ih]

private lemma listEnergy_cauchyVerts {k : ℕ} {h : Fin k → ℕ}
    (I : ∀ i : Fin k, StrictPart (h i)) :
    listEnergy (cauchyVerts I) = ∑ i : Fin k, h i := by
  unfold listEnergy cauchyVerts
  rw [List.map_flatMap, list_sum_flatMap]
  have hterm : ∀ i : Fin k,
      (List.map (fun u : Fin k × ℕ => 2 * u.2 + 1)
        (List.map (fun g => (i, g)) ((I i).1.sort (· ≤ ·)))).sum = h i := by
    intro i
    rw [List.map_map]
    have hcomp : ((fun u : Fin k × ℕ => 2 * u.2 + 1) ∘ fun g => (i, g)) =
        (fun g => 2 * g + 1) := rfl
    rw [hcomp]
    have hsum : (((I i).1.sort (· ≤ ·)).map (fun g => 2 * g + 1)).sum =
        ∑ g ∈ (I i).1, (2 * g + 1) := by
      have hnd : ((I i).1.sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
      rw [← List.sum_toFinset _ hnd]
      congr 1
      ext g; simp
    rw [hsum, (I i).2]
  rw [List.map_congr_left (fun i _ => hterm i), ← List.ofFn_eq_map, List.sum_ofFn]

/-! ## Section 3c: Cluster grouping (`ε_perm`), `wedgeCoeff`, `I_fusion`, `twoPtFusion` -/

/-- Sign of the stable permutation grouping sites `0, ..., k - 1` by cluster `blk : Fin k → Fin s`. -/
private def epsPerm {k s : ℕ} (blk : Fin k → Fin s) (h : Fin k → ℕ) : ℤ :=
  (-1 : ℤ) ^
    ((Finset.univ.filter fun p : Fin k × Fin k => p.1 < p.2 ∧ blk p.2 < blk p.1).sum
      fun p => h p.1 * h p.2)

private lemma epsPerm_pm_one {k s : ℕ} (blk : Fin k → Fin s) (h : Fin k → ℕ) :
    epsPerm blk h = 1 ∨ epsPerm blk h = -1 := by
  unfold epsPerm
  exact neg_one_pow_eq_or ℤ _

private lemma epsPerm_monotone {k s : ℕ} (blk : Fin k → Fin s) (h : Fin k → ℕ)
    (hmono : Monotone blk) : epsPerm blk h = 1 := by
  unfold epsPerm
  have hempty : Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2 ∧ blk p.2 < blk p.1) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro p _ ⟨hlt, hgt⟩
    exact not_lt.mpr (hmono (le_of_lt hlt)) hgt
  rw [hempty, Finset.sum_empty, pow_zero]

/-- Ordered vertices of a single site `i`. -/
private def siteVerts {k : ℕ} {h : Fin k → ℕ} (I : ∀ i : Fin k, StrictPart (h i)) (i : Fin k) :
    List (Fin k × ℕ) :=
  ((I i).1.sort (· ≤ ·)).map fun g => (i, g)

private lemma siteVerts_length_mod_two {k : ℕ} {h : Fin k → ℕ}
    (I : ∀ i : Fin k, StrictPart (h i)) (i : Fin k) :
    (siteVerts I i).length % 2 = h i % 2 := by
  have hlen : (siteVerts I i).length = (I i).1.card := by
    simp [siteVerts]
  have h2 : ∑ g ∈ (I i).1, (2 * g + 1) = h i := (I i).2
  have hsum : ∑ g ∈ (I i).1, (2 * g + 1) = 2 * (∑ g ∈ (I i).1, g) + (I i).1.card := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_one]
  omega

/-- Sites in cluster `j` in increasing order of `Fin k`. -/
private def clusterSites {k s : ℕ} (blk : Fin k → Fin s) (j : Fin s) : List (Fin k) :=
  (List.finRange k).filter (fun i => decide (blk i = j))

/-- Ordered vertices of cluster `j`, built only from the cluster's local input `I_j`. -/
private def clusterVertsSub {k s : ℕ} (blk : Fin k → Fin s) {h : Fin k → ℕ} (j : Fin s)
    (I_j : (i : { i : Fin k // blk i = j }) → StrictPart (h i.1)) : List (Fin k × ℕ) :=
  (clusterSites blk j).attach.flatMap fun ⟨i, hi⟩ =>
    ((I_j ⟨i, by simpa [clusterSites] using hi⟩).1.sort (· ≤ ·)).map fun g => (i, g)

private lemma list_flatMap_attach {α β : Type} (l : List α) (f : α → List β) :
    l.attach.flatMap (fun x => f x.1) = l.flatMap f := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.attach_cons, List.flatMap_cons, List.flatMap_map, ih]

private lemma clusterVertsSub_eq {k s : ℕ} (blk : Fin k → Fin s) {h : Fin k → ℕ}
    (I : ∀ i : Fin k, StrictPart (h i)) (j : Fin s) :
    clusterVertsSub blk j (fun i => I i.1) = (clusterSites blk j).flatMap (siteVerts I) := by
  unfold clusterVertsSub siteVerts
  exact list_flatMap_attach (clusterSites blk j)
    (fun i => ((I i).1.sort (· ≤ ·)).map fun g => (i, g))

private def groupedVerts {k s : ℕ} (blk : Fin k → Fin s) {h : Fin k → ℕ}
    (I : ∀ i : Fin k, StrictPart (h i)) : List (Fin k × ℕ) :=
  (List.finRange s).flatMap fun j => (clusterSites blk j).flatMap (siteVerts I)

/-! ### Bubble-sort lemma for grouping `cauchyVerts` by `blk` -/

private def groupByBlk {k s : ℕ} (blk : Fin k → Fin s) (l : List (Fin k)) : List (Fin k) :=
  (List.finRange s).flatMap fun j => l.filter (fun i => decide (blk i = j))

private def blkInvSet {k s : ℕ} (blk : Fin k → Fin s) (l : List (Fin k)) :
    Finset (Fin l.length × Fin l.length) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ blk (l.get p.2) < blk (l.get p.1)

private def blkWeightedInv {α : Type} {k s : ℕ} (blk : Fin k → Fin s) (f : Fin k → List α)
    (l : List (Fin k)) : ℕ :=
  (blkInvSet blk l).sum fun p => (f (l.get p.1)).length * (f (l.get p.2)).length

private lemma groupByBlk_of_sorted {k s : ℕ} (blk : Fin k → Fin s) :
    ∀ (l : List (Fin k)), (blkInvSet blk l).card = 0 → groupByBlk blk l = l := by
  intro l
  induction l with
  | nil => intro _; simp [groupByBlk]
  | cons a rest ih =>
    intro h0
    have hno : ∀ p : Fin (a :: rest).length × Fin (a :: rest).length,
        p.1 < p.2 → blk ((a :: rest).get p.1) ≤ blk ((a :: rest).get p.2) := by
      intro p hlt
      by_contra hgt
      have hmem : p ∈ blkInvSet blk (a :: rest) := by
        simp only [blkInvSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hlt, lt_of_not_ge hgt⟩
      have hpos : 0 < (blkInvSet blk (a :: rest)).card := Finset.card_pos.mpr ⟨p, hmem⟩
      omega
    have ha_le : ∀ b ∈ rest, blk a ≤ blk b := by
      intro b hb
      rcases List.mem_iff_get.mp hb with ⟨idx, rfl⟩
      exact hno (0, idx.succ) (Fin.succ_pos idx)
    have hrest0 : (blkInvSet blk rest).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro p hp
      simp only [blkInvSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hle := hno (p.1.succ, p.2.succ) (Fin.succ_lt_succ_iff.mpr hp.1)
      exact not_lt.mpr hle hp.2
    have hih := ih hrest0
    -- Split `List.finRange s` around `blk a`
    have hfin : List.finRange s =
        (List.finRange s).take (blk a).1 ++ blk a :: (List.finRange s).drop ((blk a).1 + 1) := by
      conv_lhs => rw [← List.take_append_drop (blk a).1 (List.finRange s)]
      rw [List.drop_eq_getElem_cons (by simp)]
      simp
    have hlt_empty : ∀ l' : List (Fin k), (∀ x ∈ l', blk a ≤ blk x) →
        ((List.finRange s).take (blk a).1).flatMap (fun j => l'.filter (fun i => decide (blk i = j))) = [] := by
      intro l' hl'
      rw [List.flatMap_eq_nil_iff]
      intro j hj
      rw [List.filter_eq_nil_iff]
      intro x hx
      have hj_lt : j < blk a := by
        rcases List.mem_iff_getElem.mp hj with ⟨idx, hidx, rfl⟩
        have hlen : idx < (blk a).1 := by
          simp only [List.length_take, List.length_finRange, lt_min_iff] at hidx; exact hidx.1
        simp only [List.getElem_take, List.getElem_finRange]
        exact Fin.mk_lt_mk.mpr hlen
      have hxle := hl' x hx
      simp only [decide_eq_true_eq]
      exact ne_of_gt (lt_of_lt_of_le hj_lt hxle)
    have hgt_eq :
        ((List.finRange s).drop ((blk a).1 + 1)).flatMap
          (fun j => (a :: rest).filter (fun i => decide (blk i = j))) =
        ((List.finRange s).drop ((blk a).1 + 1)).flatMap
          (fun j => rest.filter (fun i => decide (blk i = j))) := by
      apply List.flatMap_congr
      intro j hj
      have hj_gt : blk a < j := by
        rcases List.mem_iff_getElem.mp hj with ⟨idx, hidx, rfl⟩
        have hlt_s : (blk a).1 + 1 + idx < s := by
          simp only [List.length_drop, List.length_finRange] at hidx; omega
        simp only [List.getElem_drop, List.getElem_finRange, Fin.lt_def, Fin.val_cast]
        omega
      simp [ne_of_lt hj_gt]
    unfold groupByBlk at hih ⊢
    rw [hfin, List.flatMap_append, List.flatMap_cons] at hih ⊢
    rw [hlt_empty rest ha_le, List.nil_append] at hih
    rw [hlt_empty (a :: rest) (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx'; exact le_rfl; exact ha_le x hx'),
      List.nil_append]
    rw [hgt_eq, List.filter_cons, if_pos (by simp), List.cons_append, hih]

private lemma exists_adj_inv {k s : ℕ} (blk : Fin k → Fin s) (l : List (Fin k))
    (hpos : 0 < (blkInvSet blk l).card) :
    ∃ (pre post : List (Fin k)) (a b : Fin k),
      l = pre ++ a :: b :: post ∧ blk b < blk a := by
  by_contra hno
  push Not at hno
  have hadj : ∀ (i : ℕ) (h1 : i + 1 < l.length),
      blk (l[i]'(by omega)) ≤ blk (l[i + 1]'h1) := by
    intro i h1
    by_contra hgt
    have hsplit : l = l.take i ++ l[i] :: l[i + 1] :: l.drop (i + 2) := by
      conv_lhs => rw [← List.take_append_drop i l]
      rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons h1]
    exact not_lt.mpr (hno (l.take i) (l.drop (i + 2)) l[i] l[i + 1] hsplit) (lt_of_not_ge hgt)
  -- By induction on `d`, `i + d < l.length → blk l[i] ≤ blk l[i + d]`
  have hmono : ∀ (d i : ℕ) (h : i + d < l.length),
      blk (l[i]'(by omega)) ≤ blk (l[i + d]'h) := by
    intro d
    induction d with
    | zero => intro i h; exact le_rfl
    | succ d ih =>
      intro i h
      exact le_trans (ih i (by omega)) (hadj (i + d) h)
  rcases Finset.card_pos.mp hpos with ⟨p, hp⟩
  simp only [blkInvSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  have hle : blk (l[p.1.1]'p.1.2) ≤ blk (l[p.2.1]'p.2.2) := by
    have h := hmono (p.2.1 - p.1.1) p.1.1 (by have : p.1.1 < p.2.1 := hp.1; omega)
    simpa [show p.1.1 + (p.2.1 - p.1.1) = p.2.1 by have : p.1.1 < p.2.1 := hp.1; omega] using h
  exact not_lt.mpr hle hp.2

private lemma swap_adj_blkInv {α : Type} {k s : ℕ} (blk : Fin k → Fin s) (f : Fin k → List α)
    (pre post : List (Fin k)) (a b : Fin k) (hba : blk b < blk a) :
    let l := pre ++ a :: b :: post
    let l' := pre ++ b :: a :: post
    (blkInvSet blk l).card = (blkInvSet blk l').card + 1 ∧
    blkWeightedInv blk f l = blkWeightedInv blk f l' + (f a).length * (f b).length ∧
    groupByBlk blk l = groupByBlk blk l' := by
  dsimp only
  set l := pre ++ a :: b :: post
  set l' := pre ++ b :: a :: post
  have hlen : l.length = l'.length := by simp [l, l']
  let i₀ : Fin l.length := ⟨pre.length, by simp [l]⟩
  let i₁ : Fin l.length := ⟨pre.length + 1, by simp [l]⟩
  let i₀' : Fin l'.length := ⟨pre.length, by simp [l']⟩
  let i₁' : Fin l'.length := ⟨pre.length + 1, by simp [l']⟩
  let e : Fin l.length ≃ Fin l'.length := (Fin.castOrderIso hlen).toEquiv
  let sw : Fin l.length ≃ Fin l'.length := (Equiv.swap i₀ i₁).trans e
  have hsw_val_fwd : ∀ x : Fin l.length, (sw x).1 =
      if x.1 = pre.length then pre.length + 1
      else if x.1 = pre.length + 1 then pre.length
      else x.1 := by
    intro x
    by_cases hx0 : x = i₀
    · subst hx0; simp [sw, e, i₀, i₁]
    · by_cases hx1 : x = i₁
      · subst hx1; simp [sw, e, i₀, i₁]
      · have hne0 : x.1 ≠ pre.length := fun h => hx0 (Fin.ext h)
        have hne1 : x.1 ≠ pre.length + 1 := fun h => hx1 (Fin.ext h)
        simp only [sw, e, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hx0 hx1,
          RelIso.coe_fn_toEquiv, if_neg hne0, if_neg hne1]
        rfl
  have hget_sw : ∀ x : Fin l.length, l'.get (sw x) = l.get x := by
    intro x
    by_cases hx0 : x = i₀
    · subst hx0
      have hsw : sw i₀ = i₁' := Fin.ext (by rw [hsw_val_fwd]; simp [i₀, i₁'])
      rw [hsw]; simp [l, l', i₀, i₁', List.get_eq_getElem]
    · by_cases hx1 : x = i₁
      · subst hx1
        have hsw : sw i₁ = i₀' := Fin.ext (by rw [hsw_val_fwd]; simp [i₁, i₀'])
        rw [hsw]; simp [l, l', i₁, i₀', List.get_eq_getElem]
      · have hne0 : x.1 ≠ pre.length := fun h => hx0 (Fin.ext h)
        have hne1 : x.1 ≠ pre.length + 1 := fun h => hx1 (Fin.ext h)
        have hsw : (sw x).1 = x.1 := by rw [hsw_val_fwd, if_neg hne0, if_neg hne1]
        rw [List.get_eq_getElem, List.get_eq_getElem]
        by_cases hlt : x.1 < pre.length
        · have hlt' : (sw x).1 < pre.length := by rw [hsw]; exact hlt
          change (pre ++ b :: a :: post)[(sw x).1]'_ = (pre ++ a :: b :: post)[x.1]'_
          rw [List.getElem_append_left hlt', List.getElem_append_left hlt]
          congr 1
        · have hge : pre.length + 2 ≤ x.1 := by omega
          have hge1 : pre.length ≤ x.1 := by omega
          have hge1' : pre.length ≤ (sw x).1 := by rw [hsw]; exact hge1
          set m := x.1 - pre.length - 2
          have hsub : x.1 - pre.length = m + 2 := by omega
          change (pre ++ b :: a :: post)[(sw x).1]'_ = (pre ++ a :: b :: post)[x.1]'_
          rw [List.getElem_append_right hge1', List.getElem_append_right hge1]
          simp only [hsw, hsub, List.getElem_cons_succ]
  have hp01_mem : (i₀, i₁) ∈ blkInvSet blk l := by
    simp only [blkInvSet, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨Fin.mk_lt_mk.mpr (by omega), ?_⟩
    simp [l, i₀, i₁, List.get_eq_getElem, hba]
  have hmap : (blkInvSet blk l).erase (i₀, i₁) =
      (blkInvSet blk l').map ⟨fun q => (sw.symm q.1, sw.symm q.2), fun q₁ q₂ h =>
        Prod.ext (sw.symm.injective (congrArg Prod.fst h))
          (sw.symm.injective (congrArg Prod.snd h))⟩ := by
    ext ⟨x, y⟩
    simp only [Finset.mem_erase, blkInvSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_map]
    constructor
    · rintro ⟨hne, hlt, hgt⟩
      refine ⟨(sw x, sw y), ⟨?_, ?_⟩, Prod.ext (Equiv.symm_apply_apply sw x) (Equiv.symm_apply_apply sw y)⟩
      · have hlt_val : x.1 < y.1 := hlt
        have hnotboth : ¬ (x.1 = pre.length ∧ y.1 = pre.length + 1) := by
          rintro ⟨h1, h2⟩
          exact hne (Prod.ext (Fin.ext h1) (Fin.ext h2))
        change (sw x).1 < (sw y).1
        rw [hsw_val_fwd x, hsw_val_fwd y]
        split_ifs <;> omega
      · rw [hget_sw, hget_sw]; exact hgt
    · rintro ⟨⟨x', y'⟩, ⟨hlt', hgt'⟩, heqp⟩
      rcases Prod.mk.inj heqp with ⟨rfl, rfl⟩
      have hget1 : l.get (sw.symm x') = l'.get x' := by
        have := (hget_sw (sw.symm x')).symm
        rwa [Equiv.apply_symm_apply] at this
      have hget2 : l.get (sw.symm y') = l'.get y' := by
        have := (hget_sw (sw.symm y')).symm
        rwa [Equiv.apply_symm_apply] at this
      have hgt : blk (l.get (sw.symm y')) < blk (l.get (sw.symm x')) := by
        rw [hget1, hget2]; exact hgt'
      have hne : (sw.symm x', sw.symm y') ≠ (i₀, i₁) := by
        intro heq
        have hx' : x' = sw i₀ := by
          have h1 : sw.symm x' = i₀ := congrArg Prod.fst heq
          rw [← h1, Equiv.apply_symm_apply]
        have hy' : y' = sw i₁ := by
          have h2 : sw.symm y' = i₁ := congrArg Prod.snd heq
          rw [← h2, Equiv.apply_symm_apply]
        have : (sw i₀).1 < (sw i₁).1 := by rw [← hx', ← hy']; exact hlt'
        rw [hsw_val_fwd i₀, hsw_val_fwd i₁] at this
        simp [i₀, i₁] at this
      refine ⟨hne, ?_, hgt⟩
      by_contra hnotlt
      have hge : (sw.symm y').1 ≤ (sw.symm x').1 := Nat.le_of_not_lt hnotlt
      have hneq : sw.symm x' ≠ sw.symm y' := fun h => ne_of_lt hlt' (sw.symm.injective h)
      have hlt_rev : (sw.symm y').1 < (sw.symm x').1 := lt_of_le_of_ne hge (fun h => hneq (Fin.ext h).symm)
      have hlt'_val : x'.1 < y'.1 := hlt'
      have hsw_val : ∀ z : Fin l'.length, (sw.symm z).1 =
          if z.1 = pre.length then pre.length + 1
          else if z.1 = pre.length + 1 then pre.length
          else z.1 := by
        intro z
        have h1 : (sw (sw.symm z)).1 = z.1 := congrArg Fin.val (Equiv.apply_symm_apply sw z)
        rw [hsw_val_fwd] at h1
        split_ifs at h1 ⊢ <;> omega
      rw [hsw_val x', hsw_val y'] at hlt_rev
      have hboth : x'.1 = pre.length ∧ y'.1 = pre.length + 1 := by
        split_ifs at hlt_rev <;> omega
      have hx'eq : x' = i₀' := Fin.ext hboth.1
      have hy'eq : y' = i₁' := Fin.ext hboth.2
      rw [hx'eq, hy'eq] at hgt'
      have hb : l'.get i₀' = b := by simp [l', i₀', List.get_eq_getElem]
      have ha : l'.get i₁' = a := by simp [l', i₁', List.get_eq_getElem]
      rw [hb, ha] at hgt'
      exact lt_asymm hba hgt'
  refine ⟨?_, ?_, ?_⟩
  · have h1 := Finset.card_erase_add_one hp01_mem
    rw [hmap, Finset.card_map] at h1
    omega
  · unfold blkWeightedInv
    rw [← Finset.add_sum_erase _ _ hp01_mem, hmap, Finset.sum_map, add_comm]
    have h01 : (f (l.get i₀)).length * (f (l.get i₁)).length = (f a).length * (f b).length := by
      simp [l, i₀, i₁, List.get_eq_getElem]
    rw [h01]
    congr 1
    apply Finset.sum_congr rfl
    intro q _
    change (f (l.get (sw.symm q.1))).length * (f (l.get (sw.symm q.2))).length =
      (f (l'.get q.1)).length * (f (l'.get q.2)).length
    have h1 : l.get (sw.symm q.1) = l'.get q.1 := by
      have := (hget_sw (sw.symm q.1)).symm; rwa [Equiv.apply_symm_apply] at this
    have h2 : l.get (sw.symm q.2) = l'.get q.2 := by
      have := (hget_sw (sw.symm q.2)).symm; rwa [Equiv.apply_symm_apply] at this
    rw [h1, h2]
  · unfold groupByBlk
    apply List.flatMap_congr
    intro j _
    simp only [l, l', List.filter_append, List.filter_cons, decide_eq_true_eq]
    have hne : blk a ≠ blk b := ne_of_gt hba
    by_cases ha : blk a = j
    · have hb : blk b ≠ j := fun h => hne (ha.trans h.symm)
      simp [ha, hb]
    · by_cases hb : blk b = j
      · simp [ha, hb]
      · simp [ha, hb]

private lemma pfaffianList_groupByBlk {α R : Type} [CommRing R] {M : α → α → R}
    (hskew : ∀ x y, M y x = - M x y) {k s : ℕ} (blk : Fin k → Fin s) (f : Fin k → List α) :
    ∀ (l : List (Fin k)),
      pfaffianList M (l.flatMap f) =
        (-1 : R) ^ blkWeightedInv blk f l * pfaffianList M ((groupByBlk blk l).flatMap f) := by
  intro l
  induction hc : (blkInvSet blk l).card using Nat.strong_induction_on generalizing l with
  | _ c ih =>
    cases c with
    | zero =>
      have hgrp := groupByBlk_of_sorted blk l hc
      have hemp : blkInvSet blk l = ∅ := Finset.card_eq_zero.mp hc
      simp [blkWeightedInv, hemp, hgrp]
    | succ c =>
      have hpos : 0 < (blkInvSet blk l).card := by omega
      rcases exists_adj_inv blk l hpos with ⟨pre, post, a, b, hl, hba⟩
      set l' := pre ++ b :: a :: post
      have hsw := swap_adj_blkInv blk f pre post a b hba
      dsimp only at hsw
      rw [← hl] at hsw
      have hc' : (blkInvSet blk l').card = c := by
        have h1 : (blkInvSet blk l).card = (blkInvSet blk l').card + 1 := hsw.1
        omega
      have hih := ih c (by omega) l' hc'
      have hpf : pfaffianList M (l.flatMap f) =
          (-1 : R) ^ ((f a).length * (f b).length) * pfaffianList M (l'.flatMap f) := by
        rw [hl]
        simp only [l', List.flatMap_append, List.flatMap_cons]
        simpa [List.append_assoc] using
          pfaffianList_swap_blocks hskew (pre.flatMap f) (f a) (f b) (post.flatMap f)
      rw [hpf, hih, hsw.2.1, hsw.2.2, pow_add]
      ring

private lemma pfaffianList_cauchyVerts_eq_grouped {R : Type} [CommRing R]
    {k s : ℕ} (blk : Fin k → Fin s) {h : Fin k → ℕ}
    {M : (Fin k × ℕ) → (Fin k × ℕ) → R} (hskew : ∀ x y, M y x = - M x y)
    (I : ∀ i : Fin k, StrictPart (h i)) :
    pfaffianList M (cauchyVerts I) =
      (epsPerm blk h : R) * pfaffianList M (groupedVerts blk I) := by
  have h1 : cauchyVerts I = (List.finRange k).flatMap (siteVerts I) := rfl
  have h2 : groupedVerts blk I = (groupByBlk blk (List.finRange k)).flatMap (siteVerts I) := by
    unfold groupedVerts groupByBlk clusterSites
    rw [List.flatMap_assoc]
  rw [h1, h2, pfaffianList_groupByBlk hskew blk (siteVerts I) (List.finRange k)]
  congr 1
  -- Show `blkWeightedInv blk (siteVerts I) (List.finRange k) ≡ ∑_{i₁ < i₂, blk i₂ < blk i₁} h i₁ * h i₂ (mod 2)`
  unfold epsPerm blkWeightedInv blkInvSet
  push_cast
  have hpar : ∀ a b : ℕ, a % 2 = b % 2 → (-1 : R) ^ a = (-1 : R) ^ b := by
    intro a b hab
    have h1 : a = 2 * (a / 2) + a % 2 := (Nat.div_add_mod a 2).symm
    have h2 : b = 2 * (b / 2) + b % 2 := (Nat.div_add_mod b 2).symm
    rw [h1, h2, hab, pow_add, pow_add, pow_mul, pow_mul]
    simp
  apply hpar
  -- Identify the index finset `Fin (List.finRange k).length` with `Fin k`
  have hlen : (List.finRange k).length = k := List.length_finRange
  let e : Fin (List.finRange k).length ≃ Fin k := (Fin.castOrderIso hlen).toEquiv
  have hget : ∀ x : Fin (List.finRange k).length, (List.finRange k).get x = e x := by
    intro x; apply Fin.ext; simp [e]
  have hsum_eq :
      (∑ p ∈ Finset.univ.filter (fun p : Fin (List.finRange k).length × Fin (List.finRange k).length =>
          p.1 < p.2 ∧ blk ((List.finRange k).get p.2) < blk ((List.finRange k).get p.1)),
        (siteVerts I ((List.finRange k).get p.1)).length *
          (siteVerts I ((List.finRange k).get p.2)).length) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2 ∧ blk p.2 < blk p.1),
        (siteVerts I p.1).length * (siteVerts I p.2).length := by
    refine Finset.sum_bij (fun p _ => (e p.1, e p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hget] at hp ⊢
      exact ⟨by simpa [e] using hp.1, hp.2⟩
    · intro p₁ _ p₂ _ heq
      exact Prod.ext (e.injective (congrArg Prod.fst heq)) (e.injective (congrArg Prod.snd heq))
    · intro q hq
      refine ⟨(e.symm q.1, e.symm q.2), ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hget, Equiv.apply_symm_apply] at hq ⊢
      exact ⟨by simpa [e] using hq.1, hq.2⟩
    · intro p _; simp only [hget]
  rw [hsum_eq]
  -- Now compare `∑ p, a p % 2 = ∑ p, b p % 2` termwise
  have hmod_sum : ∀ {ι : Type} (S : Finset ι) (f g : ι → ℕ),
      (∀ x ∈ S, f x % 2 = g x % 2) → (∑ x ∈ S, f x) % 2 = (∑ x ∈ S, g x) % 2 := by
    intro ι S f g hfg
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have h1 := hfg a (Finset.mem_insert_self a s)
      have h2 := ih (fun x hx => hfg x (Finset.mem_insert_of_mem hx))
      omega
  apply hmod_sum
  intro p _
  have h1 := siteVerts_length_mod_two I p.1
  have h2 := siteVerts_length_mod_two I p.2
  rw [Nat.mul_mod, h1, h2, ← Nat.mul_mod]

/-! ### Wedge-coefficient determinant, `clusterFusion`, `I_fusion`, and `twoPtFusion` -/

/-- Determinant giving the coefficient of `e_E` in `⋀_{u ∈ L'} θ_{α(u.1)}(ψ_{u.2})`. -/
private def wedgeCoeff {R : Type} [CommRing R] {k : ℕ} (α : Fin k → R)
    (L' : List (Fin k × ℕ)) {e : ℕ} (E : StrictPart e) : R :=
  if hlen : L'.length = E.1.card then
    Matrix.det (Matrix.of fun r c : Fin E.1.card =>
      let g := (E.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort]; exact c.2)
      let u := L'[r.1]'(by rw [hlen]; exact r.2)
      (Nat.choose g u.2 : R) * (α u.1) ^ (g - u.2))
  else 0

/-- Cluster-local fusion coefficient `I_e^J` on a cluster vertex list `L`. -/
private def clusterFusion {R : Type} [CommRing R] {k : ℕ}
    (A_intra : (Fin k × ℕ) → (Fin k × ℕ) → R) (α : Fin k → R)
    (L : List (Fin k × ℕ)) {e : ℕ} (E : StrictPart e) : R :=
  ∑ S : Finset (Fin L.length),
    (-1 : R) ^ subsetInv S *
      pfaffianList A_intra (sublistVec L.get S) *
      wedgeCoeff α (sublistVec L.get Sᶜ) E

private lemma wedgeCoeff_map_ringHom {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    {k : ℕ} (α : Fin k → R) (L' : List (Fin k × ℕ)) {e : ℕ} (E : StrictPart e) :
    φ (wedgeCoeff α L' E) = wedgeCoeff (φ ∘ α) L' E := by
  unfold wedgeCoeff
  split_ifs with hlen
  · rw [RingHom.map_det]
    congr 1; ext r c
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_mul, map_natCast,
      map_pow, Function.comp_apply]
  · simp

private lemma clusterFusion_map_ringHom {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    {k : ℕ} (A_intra : (Fin k × ℕ) → (Fin k × ℕ) → R) (α : Fin k → R)
    (L : List (Fin k × ℕ)) {e : ℕ} (E : StrictPart e) :
    φ (clusterFusion A_intra α L E) =
      clusterFusion (fun x y => φ (A_intra x y)) (φ ∘ α) L E := by
  unfold clusterFusion
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro S _
  rw [map_mul, map_mul, map_pow, map_neg, map_one, pfaffianList_map_ringHom, wedgeCoeff_map_ringHom]

/-- `ℤ`-valued Cauchy kernel `κ_{0, 1}(ψ_m, ψ_b) = (-1)^{b+1} C(m + b, m)`. -/
private def twoPtKernelZ (m b : ℕ) : ℤ :=
  (-1 : ℤ) ^ (b + 1) * (Nat.choose (m + b) m : ℤ)

/-- `ℤ`-valued intra-cluster skew pairing for two sites at offsets `(0, 1)`. -/
private def twoPtIntraZ (a b : Fin 2 × ℕ) : ℤ :=
  if a.1 = b.1 then 0
  else if a.1 = 0 then twoPtKernelZ a.2 b.2
  else - twoPtKernelZ b.2 a.2

/-- Concrete `ℤ`-valued two-point fusion map `I_e^{h, g} : V_{h/2} ⊗ V_{g/2} → V_{e/2}`. -/
private def twoPtFusionDef (e g h : ℕ) (H : StrictPart h) (B : StrictPart g) (A : StrictPart e) : ℤ :=
  let L : List (Fin 2 × ℕ) :=
    ((H.1.sort (· ≤ ·)).map fun m => ((0 : Fin 2), m)) ++
    ((B.1.sort (· ≤ ·)).map fun b => ((1 : Fin 2), b))
  clusterFusion twoPtIntraZ ![(0 : ℤ), 1] L A

/-- Cluster fusion map `I_fusion` over any field `K`. -/
private def clusterFusionK {K : Type} [Field K] {k s : ℕ} (blk : Fin k → Fin s)
    (α : Fin k → K) (h : Fin k → ℕ) (j : Fin s) (e : ℕ)
    (I_j : (i : { i : Fin k // blk i = j }) → StrictPart (h i.1)) (E : StrictPart e) : K :=
  clusterFusion (cauchyPairEntry α) α (clusterVertsSub blk j I_j) E

/-- Singleton cluster at offset `0` acts as the identity map. -/
private lemma clusterFusionK_singleton {K : Type} [Field K] {k s : ℕ} (blk : Fin k → Fin s)
    (α : Fin k → K) (h : Fin k → ℕ) (j : Fin s) (i₀ : Fin k)
    (h_sing : ∀ i : Fin k, blk i = j ↔ i = i₀) (hα₀ : α i₀ = 0) (e : ℕ)
    (I_j : (i : { i : Fin k // blk i = j }) → StrictPart (h i.1)) (E : StrictPart e) :
    clusterFusionK blk α h j e I_j E =
      if E.1 = (I_j ⟨i₀, (h_sing i₀).mpr rfl⟩).1 then 1 else 0 := by
  have hsites : clusterSites blk j = [i₀] := by
    unfold clusterSites
    have hnd : ((List.finRange k).filter (fun i => decide (blk i = j))).Nodup :=
      (List.nodup_finRange k).filter _
    have hmem : ∀ i, i ∈ (List.finRange k).filter (fun i => decide (blk i = j)) ↔ i = i₀ := by
      intro i; simp [h_sing]
    cases hfilt : (List.finRange k).filter (fun i => decide (blk i = j)) with
    | nil =>
      have := (hmem i₀).mpr rfl
      rw [hfilt] at this; simp at this
    | cons x xs =>
      have hx : x = i₀ := (hmem x).mp (by rw [hfilt]; simp)
      subst x
      cases xs with
      | nil => rfl
      | cons y ys =>
        have hy : y = i₀ := (hmem y).mp (by rw [hfilt]; simp)
        subst y
        rw [hfilt] at hnd
        simp at hnd
  have hverts : clusterVertsSub blk j I_j =
      ((I_j ⟨i₀, (h_sing i₀).mpr rfl⟩).1.sort (· ≤ ·)).map fun g => (i₀, g) := by
    unfold clusterVertsSub
    have hattach : (clusterSites blk j).attach = [⟨i₀, by rw [hsites]; simp⟩] := by
      apply List.ext_getElem
      · simp [hsites]
      · intro idx hi1 hi2
        have hidx0 : idx = 0 := by simp [hsites] at hi1; omega
        subst hidx0
        apply Subtype.ext
        have : (clusterSites blk j)[0]'(by simp [hsites]) = i₀ := by simp [hsites]
        simpa using this
    rw [hattach]
    simp
  unfold clusterFusionK clusterFusion
  set L := clusterVertsSub blk j I_j
  -- Every vertex in `L` has site `i₀`, so `cauchyPairEntry α` vanishes identically on `L`
  have hsite_L : ∀ u ∈ L, u.1 = i₀ := by
    intro u hu; rw [hverts] at hu; rcases List.mem_map.mp hu with ⟨g, _, rfl⟩; rfl
  -- Only `S = ∅` has nonzero `pfaffianList (cauchyPairEntry α) (sublistVec L.get S)`
  rw [Finset.sum_eq_single (∅ : Finset (Fin L.length))]
  · have hinv0 : subsetInv (∅ : Finset (Fin L.length)) = 0 := by simp [subsetInv]
    have hsub0 : sublistVec L.get (∅ : Finset (Fin L.length)) = [] := sublistVec_empty _
    have hsub1 : sublistVec L.get (∅ : Finset (Fin L.length))ᶜ = L := by
      rw [Finset.compl_empty, sublistVec_univ, List.ofFn_get]
    rw [hinv0, pow_zero, one_mul, hsub0, pfaffianList, one_mul, hsub1]
    -- Now compute `wedgeCoeff α L E` where `L = (I₀.1.sort).map (i₀, ·)` and `α i₀ = 0`
    set I₀ := I_j ⟨i₀, (h_sing i₀).mpr rfl⟩
    unfold wedgeCoeff
    by_cases hEq : E.1 = I₀.1
    · rw [if_pos hEq]
      have hlen : L.length = E.1.card := by rw [hverts, hEq]; simp
      rw [dif_pos hlen]
      -- The matrix is literally the identity matrix!
      have hmat : (Matrix.of fun r c : Fin E.1.card =>
          let g := (E.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort]; exact c.2)
          let u := L[r.1]'(by rw [hlen]; exact r.2)
          (Nat.choose g u.2 : K) * (α u.1) ^ (g - u.2)) = 1 := by
        ext r c
        simp only [Matrix.of_apply, Matrix.one_apply]
        have hu : L[r.1]'(by rw [hlen]; exact r.2) =
            (i₀, (E.1.sort (· ≤ ·))[r.1]'(by rw [Finset.length_sort]; exact r.2)) := by
          simp only [hverts, hEq, List.getElem_map]
        rw [hu, hα₀]
        dsimp only
        by_cases hrc : r = c
        · subst hrc; simp
        · rw [if_neg hrc]
          have hne : (E.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort]; exact c.2) ≠
              (E.1.sort (· ≤ ·))[r.1]'(by rw [Finset.length_sort]; exact r.2) := by
            intro heq
            have hnd := Finset.sort_nodup E.1 (· ≤ ·)
            have hinj := List.nodup_iff_injective_getElem.mp hnd
            have hfin := hinj (a₁ := ⟨c.1, by rw [Finset.length_sort]; exact c.2⟩)
              (a₂ := ⟨r.1, by rw [Finset.length_sort]; exact r.2⟩) heq
            exact hrc (Fin.ext (congrArg Fin.val hfin).symm)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · rw [Nat.choose_eq_zero_of_lt hlt]; simp
          · rw [zero_pow (by omega), mul_zero]
      rw [hmat, Matrix.det_one]
    · rw [if_neg hEq]
      by_cases hlen : L.length = E.1.card
      · rw [dif_pos hlen]
        have hcard : I₀.1.card = E.1.card := by
          have := hlen; rw [hverts, List.length_map, Finset.length_sort] at this; exact this
        have hex : ∃ x ∈ I₀.1, x ∉ E.1 := by
          by_contra hall
          push Not at hall
          exact hEq (Finset.eq_of_subset_of_card_le hall (le_of_eq hcard.symm)).symm
        rcases hex with ⟨x, hxI, hxE⟩
        have hxmem : x ∈ I₀.1.sort (· ≤ ·) := (Finset.mem_sort _).mpr hxI
        rcases List.mem_iff_getElem.mp hxmem with ⟨r_nat, hr_lt, hrx⟩
        have hr_card : r_nat < E.1.card := by rw [← hcard]; simpa using hr_lt
        let r₀ : Fin E.1.card := ⟨r_nat, hr_card⟩
        apply Matrix.det_eq_zero_of_row_eq_zero r₀
        intro c
        simp only [Matrix.of_apply]
        have hu : L[r₀.1]'(by rw [hlen]; exact r₀.2) = (i₀, x) := by
          simp only [hverts, List.getElem_map, r₀, hrx]
        rw [hu, hα₀]
        dsimp only
        have hgc : (E.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort]; exact c.2) ∈ E.1 :=
          (Finset.mem_sort _).mp (List.getElem_mem _)
        have hne : (E.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort]; exact c.2) ≠ x :=
          fun h => hxE (h ▸ hgc)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [Nat.choose_eq_zero_of_lt hlt]; simp
        · rw [zero_pow (by omega), mul_zero]
      · rw [dif_neg hlen]
  · intro S _ hSne
    cases hsub : sublistVec L.get S with
    | nil =>
      exfalso
      have := sublistVec_length L.get S
      rw [hsub] at this
      exact hSne (Finset.card_eq_zero.mp this.symm)
    | cons a rest =>
      cases rest with
      | nil => simp [pfaffianList]
      | cons b rest' =>
        have hpf0 : pfaffianList (cauchyPairEntry α) (a :: b :: rest') = 0 := by
          rw [pfaffianList]
          apply Finset.sum_eq_zero; intro idx _
          have ha_mem : a ∈ L := by
            have ha_sub : a ∈ sublistVec L.get S := by rw [hsub]; simp
            rcases sublistVec_mem ha_sub with ⟨i, _, rfl⟩; exact List.get_mem L i
          have hb_mem : (b :: rest').get idx ∈ L := by
            have hb_sub : (b :: rest').get idx ∈ sublistVec L.get S := by
              rw [hsub]; exact List.mem_cons_of_mem a (List.get_mem _ idx)
            rcases sublistVec_mem hb_sub with ⟨i, _, hi⟩
            rw [← hi]; exact List.get_mem L i
          have hsame : a.1 = ((b :: rest').get idx).1 := by
            rw [hsite_L a ha_mem, hsite_L _ hb_mem]
          simp [cauchyPairEntry, hsame]
        rw [hpf0, mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Two-point cluster `{i₀ < i₁}` at offsets `(0, 1)` matches `Int.cast ∘ twoPtFusionDef`. -/
private lemma clusterFusionK_twoPt {K : Type} [Field K] {k s : ℕ} (blk : Fin k → Fin s)
    (α : Fin k → K) (h : Fin k → ℕ) (j : Fin s) (i₀ i₁ : Fin k) (hlt : i₀ < i₁)
    (h_pair : ∀ i : Fin k, blk i = j ↔ i = i₀ ∨ i = i₁) (hα₀ : α i₀ = 0) (hα₁ : α i₁ = 1)
    (e : ℕ) (I_j : (i : { i : Fin k // blk i = j }) → StrictPart (h i.1)) (E : StrictPart e) :
    clusterFusionK blk α h j e I_j E =
      (twoPtFusionDef e (h i₁) (h i₀)
        (I_j ⟨i₀, (h_pair i₀).mpr (Or.inl rfl)⟩)
        (I_j ⟨i₁, (h_pair i₁).mpr (Or.inr rfl)⟩) E : K) := by
  have hsites : clusterSites blk j = [i₀, i₁] := by
    unfold clusterSites
    have hnd : ((List.finRange k).filter (fun i => decide (blk i = j))).Nodup :=
      (List.nodup_finRange k).filter _
    have hpw : ((List.finRange k).filter (fun i => decide (blk i = j))).Pairwise (· < ·) :=
      (List.pairwise_lt_finRange k).filter _
    have hmem : ∀ i, i ∈ (List.finRange k).filter (fun i => decide (blk i = j)) ↔ i = i₀ ∨ i = i₁ := by
      intro i; simp [h_pair]
    cases hfilt : (List.finRange k).filter (fun i => decide (blk i = j)) with
    | nil =>
      have := (hmem i₀).mpr (Or.inl rfl); rw [hfilt] at this; simp at this
    | cons x xs =>
      cases xs with
      | nil =>
        have h0 := (hmem i₀).mpr (Or.inl rfl)
        have h1 := (hmem i₁).mpr (Or.inr rfl)
        rw [hfilt] at h0 h1
        simp only [List.mem_singleton] at h0 h1
        exact absurd (h0.trans h1.symm) (ne_of_lt hlt)
      | cons y ys =>
        cases ys with
        | nil =>
          rw [hfilt] at hpw
          have hxy : x < y := by simpa using hpw
          have hx := (hmem x).mp (by rw [hfilt]; simp)
          have hy := (hmem y).mp (by rw [hfilt]; simp)
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact absurd rfl (ne_of_lt hxy)
          · rfl
          · exact absurd hxy (lt_asymm hlt)
          · exact absurd rfl (ne_of_lt hxy)
        | cons z zs =>
          exfalso
          rw [hfilt] at hnd
          have hx := (hmem x).mp (by rw [hfilt]; simp)
          have hy := (hmem y).mp (by rw [hfilt]; simp)
          have hz := (hmem z).mp (by rw [hfilt]; simp)
          simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> tauto
  set H := I_j ⟨i₀, (h_pair i₀).mpr (Or.inl rfl)⟩
  set B := I_j ⟨i₁, (h_pair i₁).mpr (Or.inr rfl)⟩
  let embed : Fin 2 × ℕ → Fin k × ℕ := fun u => (if u.1 = 0 then i₀ else i₁, u.2)
  let L₂ : List (Fin 2 × ℕ) :=
    ((H.1.sort (· ≤ ·)).map fun m => ((0 : Fin 2), m)) ++
    ((B.1.sort (· ≤ ·)).map fun b => ((1 : Fin 2), b))
  have hverts : clusterVertsSub blk j I_j = L₂.map embed := by
    unfold clusterVertsSub
    have hattach : (clusterSites blk j).attach =
        [⟨i₀, by rw [hsites]; simp⟩, ⟨i₁, by rw [hsites]; simp⟩] := by
      apply List.ext_getElem
      · simp [hsites]
      · intro idx hi1 hi2
        have hlt2 : idx < 2 := by simpa [hsites] using hi1
        apply Subtype.ext
        interval_cases idx
        · have : (clusterSites blk j)[0]'(by simp [hsites]) = i₀ := by simp [hsites]
          simpa using this
        · have : (clusterSites blk j)[1]'(by simp [hsites]) = i₁ := by simp [hsites]
          simpa using this
    rw [hattach]
    simp [L₂, embed, List.map_append, List.map_map, Function.comp_def, H, B]
  -- Compare `Int.cast (twoPtFusionDef ...)` with `clusterFusionK` via `embed`
  unfold twoPtFusionDef clusterFusionK
  change clusterFusion (cauchyPairEntry α) α (clusterVertsSub blk j I_j) E =
    (Int.castRingHom K) (clusterFusion twoPtIntraZ ![(0 : ℤ), 1] L₂ E)
  rw [clusterFusion_map_ringHom]
  have hker_eq : ∀ u v : Fin 2 × ℕ,
      cauchyPairEntry α (embed u) (embed v) = ((twoPtIntraZ u v : ℤ) : K) := by
    rintro ⟨u1, u2⟩ ⟨v1, v2⟩
    have hne01 : i₀ ≠ i₁ := ne_of_lt hlt
    have hsite : (embed (u1, u2)).1 = (embed (v1, v2)).1 ↔ u1 = v1 := by
      fin_cases u1 <;> fin_cases v1 <;> simp [embed, hne01, hne01.symm]
    unfold cauchyPairEntry twoPtIntraZ
    by_cases h1 : u1 = v1
    · rw [if_pos (hsite.mpr h1), if_pos h1, Int.cast_zero]
    · rw [if_neg (fun hc => h1 (hsite.mp hc)), if_neg h1]
      fin_cases u1 <;> fin_cases v1
      · exact absurd rfl h1
      · have he0 : embed (0, u2) = (i₀, u2) := rfl
        have he1 : embed (1, v2) = (i₁, v2) := rfl
        change cauchyKernel (α (embed (0, u2)).1) (α (embed (1, v2)).1) u2 v2 =
          ((if (0 : Fin 2) = 0 then twoPtKernelZ u2 v2 else - twoPtKernelZ v2 u2 : ℤ) : K)
        rw [he0, he1, hα₀, hα₁, if_pos rfl]
        unfold cauchyKernel twoPtKernelZ
        rw [if_neg zero_ne_one, show (0 : K) - 1 = -1 by ring, inv_neg, inv_one]
        push_cast
        have hpar : (-1 : K) ^ (u2 + (u2 + v2 + 1)) = (-1 : K) ^ (v2 + 1) := by
          have heq : u2 + (u2 + v2 + 1) = 2 * u2 + (v2 + 1) := by omega
          rw [heq, pow_add, pow_mul]; simp
        calc (-1 : K) ^ u2 * (Nat.choose (u2 + v2) u2 : K) * (-1 : K) ^ (u2 + v2 + 1)
            = (-1 : K) ^ (u2 + (u2 + v2 + 1)) * (Nat.choose (u2 + v2) u2 : K) := by
              rw [pow_add]; ring
          _ = (-1 : K) ^ (v2 + 1) * (Nat.choose (u2 + v2) u2 : K) := by rw [hpar]
      · have he0 : embed (0, v2) = (i₀, v2) := rfl
        have he1 : embed (1, u2) = (i₁, u2) := rfl
        change cauchyKernel (α (embed (1, u2)).1) (α (embed (0, v2)).1) u2 v2 =
          ((if (1 : Fin 2) = 0 then twoPtKernelZ u2 v2 else - twoPtKernelZ v2 u2 : ℤ) : K)
        rw [he0, he1, hα₀, hα₁, if_neg one_ne_zero]
        unfold cauchyKernel twoPtKernelZ
        rw [if_neg one_ne_zero, show (1 : K) - 0 = 1 by ring, inv_one, one_pow, mul_one,
          add_comm u2 v2, Nat.choose_symm_add]
        push_cast
        rw [pow_succ]
        ring
      · exact absurd rfl h1
  have hα_eq : ∀ u : Fin 2 × ℕ, α (embed u).1 = (((![(0 : ℤ), 1] : Fin 2 → ℤ) u.1 : ℤ) : K) := by
    rintro ⟨u1, u2⟩; fin_cases u1 <;> simp [embed, hα₀, hα₁]
  -- Now compare `clusterFusion` on `L₂.map embed` vs `L₂`
  rw [hverts]
  unfold clusterFusion
  have hlen_map : (L₂.map embed).length = L₂.length := List.length_map embed
  let eqIdx : Fin (L₂.map embed).length ≃ Fin L₂.length := (Fin.castOrderIso hlen_map).toEquiv
  refine Finset.sum_bij (fun S _ => S.map eqIdx.toEmbedding)
    (fun _ _ => Finset.mem_univ _)
    (fun S₁ _ S₂ _ h => Finset.map_injective _ h)
    (fun T _ => ⟨T.map eqIdx.symm.toEmbedding, Finset.mem_univ _, by ext x; simp⟩)
    ?_
  intro S _
  have hinv_eq : subsetInv (S.map eqIdx.toEmbedding) = subsetInv S := by
    unfold subsetInv
    rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro a _
    have hfilt : (S.map eqIdx.toEmbedding)ᶜ.filter (· < eqIdx a) =
        (Sᶜ.filter (· < a)).map eqIdx.toEmbedding := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨hx, hlt'⟩
        refine ⟨eqIdx.symm x, ⟨?_, ?_⟩, by simp⟩
        · intro hmem; exact hx ⟨eqIdx.symm x, hmem, by simp⟩
        · have : (eqIdx (eqIdx.symm x)).1 < (eqIdx a).1 := by simpa using hlt'
          exact Fin.mk_lt_mk.mpr (by simpa [eqIdx] using this)
      · rintro ⟨b, ⟨hb, hlt'⟩, rfl⟩
        refine ⟨?_, Fin.mk_lt_mk.mpr (by simpa [eqIdx] using hlt')⟩
        rintro ⟨c, hc, hce⟩
        exact hb ((eqIdx.injective hce) ▸ hc)
    simp only [Equiv.coe_toEmbedding]
    rw [hfilt, Finset.card_map]
  have hsub_map : ∀ T : Finset (Fin (L₂.map embed).length),
      sublistVec (L₂.map embed).get T = (sublistVec L₂.get (T.map eqIdx.toEmbedding)).map embed := by
    intro T
    unfold sublistVec
    rw [List.map_map]
    have hfin : (List.finRange L₂.length) = (List.finRange (L₂.map embed).length).map eqIdx := by
      apply List.ext_getElem
      · simp [hlen_map]
      · intro idx hi1 hi2; apply Fin.ext; simp [eqIdx]
    rw [hfin, List.filter_map, List.map_map]
    have hpred : ((fun i : Fin L₂.length => decide (i ∈ T.map eqIdx.toEmbedding)) ∘ eqIdx) =
        (fun i : Fin (L₂.map embed).length => decide (i ∈ T)) := by
      funext i; simp
    rw [hpred]
    apply List.map_congr_left
    intro i _
    simp [Function.comp_def, List.get_eq_getElem, eqIdx]
  have hcompl : Sᶜ.map eqIdx.toEmbedding = (S.map eqIdx.toEmbedding)ᶜ := by
    ext x
    simp only [Finset.mem_map, Finset.mem_compl, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨a, ha, rfl⟩ ⟨b, hb, hbe⟩
      exact ha (eqIdx.injective hbe ▸ hb)
    · intro hx
      refine ⟨eqIdx.symm x, fun h => hx ⟨eqIdx.symm x, h, by simp⟩, by simp⟩
  have hpf_map : ∀ (M₁ : (Fin k × ℕ) → (Fin k × ℕ) → K) (M₂ : (Fin 2 × ℕ) → (Fin 2 × ℕ) → K)
      (L₀ : List (Fin 2 × ℕ)), (∀ u v, M₁ (embed u) (embed v) = M₂ u v) →
      pfaffianList M₁ (L₀.map embed) = pfaffianList M₂ L₀ := by
    intro M₁ M₂ L₀ hM
    induction hn : L₀.length using Nat.strong_induction_on generalizing L₀ with
    | _ n ih =>
      match L₀ with
      | [] => simp [pfaffianList]
      | [_] => simp [pfaffianList]
      | x :: y :: rest =>
        simp only [List.map_cons, pfaffianList]
        have hlen' : (embed y :: rest.map embed).length = (y :: rest).length := by simp
        refine Finset.sum_equiv (Fin.castOrderIso hlen').toEquiv (fun _ => by simp) ?_
        intro idx _
        have hget1 : (embed y :: rest.map embed).get idx =
            embed ((y :: rest).get ((Fin.castOrderIso hlen').toEquiv idx)) := by
          simp [List.get_eq_getElem, ← List.map_cons]
        have her : (embed y :: rest.map embed).eraseIdx idx.1 =
            ((y :: rest).eraseIdx ((Fin.castOrderIso hlen').toEquiv idx).1).map embed := by
          change ((y :: rest).map embed).eraseIdx idx.1 = _
          rw [List.eraseIdx_map]; rfl
        have hlt_n : ((y :: rest).eraseIdx ((Fin.castOrderIso hlen').toEquiv idx).1).length < n := by
          rw [List.length_eraseIdx, if_pos ((Fin.castOrderIso hlen').toEquiv idx).2, ← hn]; simp
        rw [hget1, her, hM, ih _ hlt_n _ rfl]
        rfl
  have hwc_map : ∀ (L₀ : List (Fin 2 × ℕ)),
      wedgeCoeff α (L₀.map embed) E = wedgeCoeff (Int.castRingHom K ∘ ![(0 : ℤ), 1]) L₀ E := by
    intro L₀
    unfold wedgeCoeff
    have hlen' : (L₀.map embed).length = L₀.length := List.length_map embed
    by_cases hlenE : L₀.length = E.1.card
    · rw [dif_pos (hlen'.trans hlenE), dif_pos hlenE]
      congr 1; ext r c
      simp only [Matrix.of_apply, List.getElem_map, Function.comp_apply, eq_intCast]
      rw [hα_eq]
    · rw [dif_neg (by omega), dif_neg hlenE]
  rw [hinv_eq, hsub_map S, hsub_map Sᶜ, hcompl, hpf_map _ _ _ hker_eq, hwc_map]
  rfl

/-! ## Section 3d: Formal power-series coefficient extraction (Lemma 5.1(1)) -/

private lemma pfaffianList_powerSeries_coeff_congr {α K : Type} [Field K]
    {M₁ M₂ : α → α → PowerSeries K} (N : ℕ) :
    ∀ (L : List α),
      (∀ x ∈ L, ∀ y ∈ L, ∀ r ≤ N, PowerSeries.coeff r (M₁ x y) = PowerSeries.coeff r (M₂ x y)) →
      ∀ r ≤ N, PowerSeries.coeff r (pfaffianList M₁ L) = PowerSeries.coeff r (pfaffianList M₂ L) := by
  intro L
  induction hn : L.length using Nat.strong_induction_on generalizing L with
  | _ n ih =>
    intro hM r hr
    match L with
    | [] => simp [pfaffianList]
    | [_] => simp [pfaffianList]
    | a :: b :: rest =>
      simp only [pfaffianList, map_sum]
      apply Finset.sum_congr rfl
      intro j _
      have hlt : ((b :: rest).eraseIdx j.1).length < n := by
        rw [List.length_eraseIdx, if_pos j.2, ← hn]; simp
      have ha : a ∈ a :: b :: rest := by simp
      have hj : (b :: rest).get j ∈ a :: b :: rest :=
        List.mem_cons_of_mem a (List.get_mem _ j)
      have hih : ∀ k ≤ N,
          PowerSeries.coeff k (pfaffianList M₁ ((b :: rest).eraseIdx j.1)) =
          PowerSeries.coeff k (pfaffianList M₂ ((b :: rest).eraseIdx j.1)) := by
        apply ih _ hlt _ rfl
        intro x hx y hy
        exact hM x (List.mem_cons_of_mem a (List.mem_of_mem_eraseIdx hx))
          y (List.mem_cons_of_mem a (List.mem_of_mem_eraseIdx hy))
      have hneg1 : ((-1 : PowerSeries K) ^ j.1) = PowerSeries.C ((-1 : K) ^ j.1) := by simp
      rw [hneg1, mul_assoc, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
      congr 1
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      apply Finset.sum_congr rfl
      intro pq hpq
      rw [Finset.mem_antidiagonal] at hpq
      rw [hM a ha _ hj pq.1 (by omega), hih pq.2 (by omega)]

/-! ### Binary and `s`-fold splitting of `sublistVec` and `subsetInv` -/

private def leftPart {m n : ℕ} (S : Finset (Fin (m + n))) : Finset (Fin m) :=
  S.preimage (Fin.castAdd n) (Fin.castAdd_injective m n).injOn

private def rightPart {m n : ℕ} (S : Finset (Fin (m + n))) : Finset (Fin n) :=
  S.preimage (Fin.natAdd m) (Fin.natAdd_injective n m).injOn

private lemma mem_leftPart {m n : ℕ} {S : Finset (Fin (m + n))} {i : Fin m} :
    i ∈ leftPart S ↔ Fin.castAdd n i ∈ S := Finset.mem_preimage

private lemma mem_rightPart {m n : ℕ} {S : Finset (Fin (m + n))} {j : Fin n} :
    j ∈ rightPart S ↔ Fin.natAdd m j ∈ S := Finset.mem_preimage

private lemma leftPart_compl {m n : ℕ} (S : Finset (Fin (m + n))) :
    leftPart Sᶜ = (leftPart S)ᶜ := by ext i; simp [mem_leftPart]

private lemma rightPart_compl {m n : ℕ} (S : Finset (Fin (m + n))) :
    rightPart Sᶜ = (rightPart S)ᶜ := by ext j; simp [mem_rightPart]

private lemma sublistVec_concatFn {α : Type} {m n : ℕ} (u : Fin m → α) (v : Fin n → α)
    (S : Finset (Fin (m + n))) :
    sublistVec (concatFn u v) S = sublistVec u (leftPart S) ++ sublistVec v (rightPart S) := by
  unfold sublistVec
  have hfr : List.finRange (m + n) =
      (List.finRange m).map (Fin.castAdd n) ++ (List.finRange n).map (Fin.natAdd m) := by
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      simp only [List.getElem_finRange]
      by_cases hlt : k < m
      · rw [List.getElem_append_left (by simpa using hlt)]
        simp [Fin.castAdd]
      · rw [List.getElem_append_right (by simpa using le_of_not_gt hlt)]
        apply Fin.ext; simp [Fin.natAdd]; omega
  rw [hfr, List.filter_append, List.map_append, List.filter_map, List.filter_map,
    List.map_map, List.map_map]
  have h1 : ((fun i : Fin (m + n) => decide (i ∈ S)) ∘ Fin.castAdd n) =
      (fun i : Fin m => decide (i ∈ leftPart S)) := by
    funext i; simp [mem_leftPart]
  have h2 : ((fun i : Fin (m + n) => decide (i ∈ S)) ∘ Fin.natAdd m) =
      (fun j : Fin n => decide (j ∈ rightPart S)) := by
    funext j; simp [mem_rightPart]
  have h3 : (concatFn u v ∘ Fin.castAdd n) = u := by
    funext i; simp [concatFn]
  have h4 : (concatFn u v ∘ Fin.natAdd m) = v := by
    funext j
    simp only [Function.comp_apply, concatFn, Fin.val_natAdd, show ¬ m + j.1 < m by omega,
      ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
  rw [h1, h2, h3, h4]

private lemma subsetInv_split {m n : ℕ} (S : Finset (Fin (m + n))) :
    subsetInv S =
      subsetInv (leftPart S) + subsetInv (rightPart S) +
        (rightPart S).card * (leftPart S)ᶜ.card := by
  unfold subsetInv
  have hS : S = (leftPart S).image (Fin.castAdd n) ∪ (rightPart S).image (Fin.natAdd m) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_image, mem_leftPart, mem_rightPart]
    constructor
    · intro hx
      by_cases hlt : x.1 < m
      · exact Or.inl ⟨⟨x.1, hlt⟩, by simpa [Fin.castAdd] using hx, Fin.ext (by simp [Fin.castAdd])⟩
      · exact Or.inr ⟨⟨x.1 - m, by omega⟩, by
          have : Fin.natAdd m ⟨x.1 - m, by omega⟩ = x := Fin.ext (by simp [Fin.natAdd]; omega)
          rwa [this], Fin.ext (by simp [Fin.natAdd]; omega)⟩
    · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩) <;> assumption
  have hdisj : Disjoint ((leftPart S).image (Fin.castAdd n)) ((rightPart S).image (Fin.natAdd m)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨j, _, heq⟩
    have := congrArg Fin.val heq
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  have hsum_split : ∑ a ∈ S, (Sᶜ.filter (· < a)).card =
      ∑ a ∈ (leftPart S).image (Fin.castAdd n) ∪ (rightPart S).image (Fin.natAdd m),
        (Sᶜ.filter (· < a)).card := by rw [← hS]
  rw [hsum_split, Finset.sum_union hdisj,
    Finset.sum_image (fun _ _ _ _ h => Fin.castAdd_injective m n h),
    Finset.sum_image (fun _ _ _ _ h => Fin.natAdd_injective n m h)]
  have hleft : ∀ i ∈ leftPart S,
      (Sᶜ.filter (· < Fin.castAdd n i)).card = ((leftPart S)ᶜ.filter (· < i)).card := by
    intro i _
    have hfilt : Sᶜ.filter (· < Fin.castAdd n i) =
        ((leftPart S)ᶜ.filter (· < i)).image (Fin.castAdd n) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_image, mem_leftPart]
      constructor
      · rintro ⟨hxS, hxlt⟩
        have hxlt_val : x.1 < i.1 := hxlt
        have hltm : x.1 < m := lt_trans hxlt_val i.2
        refine ⟨⟨x.1, hltm⟩, ⟨?_, Fin.mk_lt_mk.mpr hxlt_val⟩, Fin.ext rfl⟩
        have hcast : Fin.castAdd n ⟨x.1, hltm⟩ = x := Fin.ext rfl
        rwa [hcast]
      · rintro ⟨k, ⟨hkS, hklt⟩, rfl⟩
        exact ⟨hkS, Fin.mk_lt_mk.mpr hklt⟩
    rw [hfilt, Finset.card_image_of_injective _ (Fin.castAdd_injective m n)]
  have hright : ∀ j ∈ rightPart S,
      (Sᶜ.filter (· < Fin.natAdd m j)).card =
        ((rightPart S)ᶜ.filter (· < j)).card + (leftPart S)ᶜ.card := by
    intro j _
    have hfilt : Sᶜ.filter (· < Fin.natAdd m j) =
        ((rightPart S)ᶜ.filter (· < j)).image (Fin.natAdd m) ∪
          (leftPart S)ᶜ.image (Fin.castAdd n) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_union, Finset.mem_image,
        mem_leftPart, mem_rightPart]
      constructor
      · rintro ⟨hxS, hxlt⟩
        have hxlt_val : x.1 < m + j.1 := hxlt
        by_cases hlt : x.1 < m
        · refine Or.inr ⟨⟨x.1, hlt⟩, ?_, Fin.ext rfl⟩
          have hcast : Fin.castAdd n ⟨x.1, hlt⟩ = x := Fin.ext rfl
          rwa [hcast]
        · refine Or.inl ⟨⟨x.1 - m, by omega⟩, ⟨?_, Fin.mk_lt_mk.mpr (by omega)⟩,
            Fin.ext (by simp; omega)⟩
          have hnat : Fin.natAdd m ⟨x.1 - m, by omega⟩ = x := Fin.ext (by simp; omega)
          rwa [hnat]
      · rintro (⟨k, ⟨hkS, hklt⟩, rfl⟩ | ⟨i, hiS, rfl⟩)
        · have hk_val : k.1 < j.1 := hklt
          exact ⟨hkS, Fin.mk_lt_mk.mpr (by simp; omega)⟩
        · have hi_lt : i.1 < m := i.2
          exact ⟨hiS, Fin.mk_lt_mk.mpr (by omega)⟩
    have hd : Disjoint (((rightPart S)ᶜ.filter (· < j)).image (Fin.natAdd m))
        ((leftPart S)ᶜ.image (Fin.castAdd n)) := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      rcases Finset.mem_image.mp h1 with ⟨k, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨i, _, heq⟩
      have := congrArg Fin.val heq
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      omega
    rw [hfilt, Finset.card_union_of_disjoint hd,
      Finset.card_image_of_injective _ (Fin.natAdd_injective n m),
      Finset.card_image_of_injective _ (Fin.castAdd_injective m n)]
  rw [Finset.sum_congr rfl hleft, Finset.sum_congr rfl hright, Finset.sum_add_distrib,
    Finset.sum_const, smul_eq_mul]
  ring

private lemma sublistVec_append_eq {α : Type} (L₁ L₂ : List α)
    (S : Finset (Fin (L₁ ++ L₂).length)) :
    let e : Fin (L₁ ++ L₂).length ≃ Fin (L₁.length + L₂.length) :=
      (Fin.castOrderIso (List.length_append)).toEquiv
    let S' := S.map e.toEmbedding
    sublistVec (L₁ ++ L₂).get S =
      sublistVec L₁.get (leftPart S') ++ sublistVec L₂.get (rightPart S') ∧
    sublistVec (L₁ ++ L₂).get Sᶜ =
      sublistVec L₁.get (leftPart S')ᶜ ++ sublistVec L₂.get (rightPart S')ᶜ ∧
    subsetInv S = subsetInv S' := by
  dsimp only
  let e : Fin (L₁ ++ L₂).length ≃ Fin (L₁.length + L₂.length) :=
    (Fin.castOrderIso (List.length_append)).toEquiv
  let S' := S.map e.toEmbedding
  have hfn : (L₁ ++ L₂).get = concatFn L₁.get L₂.get ∘ e := by
    funext i
    simp only [Function.comp_apply, concatFn, List.get_eq_getElem]
    have hev : (e i).1 = i.1 := rfl
    by_cases hlt : i.1 < L₁.length
    · rw [dif_pos (by rw [hev]; exact hlt), List.getElem_append_left hlt]
      congr 1
    · rw [dif_neg (by rw [hev]; exact hlt), List.getElem_append_right (le_of_not_gt hlt)]
      congr 1
  have hsub_map : ∀ T : Finset (Fin (L₁ ++ L₂).length),
      sublistVec (L₁ ++ L₂).get T = sublistVec (concatFn L₁.get L₂.get) (T.map e.toEmbedding) := by
    intro T
    unfold sublistVec
    have hfr : List.finRange (L₁.length + L₂.length) = (List.finRange (L₁ ++ L₂).length).map e := by
      apply List.ext_getElem
      · simp
      · intro idx hi1 hi2; apply Fin.ext; simp [e]
    rw [hfr, List.filter_map, List.map_map]
    have hpred : ((fun i : Fin (L₁.length + L₂.length) => decide (i ∈ T.map e.toEmbedding)) ∘ e) =
        (fun i : Fin (L₁ ++ L₂).length => decide (i ∈ T)) := by
      funext i; simp
    rw [hpred, hfn]
  have hcompl : Sᶜ.map e.toEmbedding = S'ᶜ := by
    ext x
    simp only [S', Finset.mem_map, Finset.mem_compl, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨a, ha, rfl⟩ ⟨b, hb, hbe⟩; exact ha (e.injective hbe ▸ hb)
    · intro hx; exact ⟨e.symm x, fun h => hx ⟨e.symm x, h, by simp⟩, by simp⟩
  have hinv : subsetInv S = subsetInv S' := by
    unfold subsetInv
    symm
    rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro a _
    have hfilt : S'ᶜ.filter (· < e a) = (Sᶜ.filter (· < a)).map e.toEmbedding := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_map, Equiv.coe_toEmbedding, S']
      constructor
      · rintro ⟨hx, hlt'⟩
        refine ⟨e.symm x, ⟨fun h => hx ⟨e.symm x, h, by simp⟩, ?_⟩, by simp⟩
        have : (e (e.symm x)).1 < (e a).1 := by simpa using hlt'
        exact Fin.mk_lt_mk.mpr (by simpa [e] using this)
      · rintro ⟨b, ⟨hb, hlt'⟩, rfl⟩
        exact ⟨fun ⟨c, hc, hce⟩ => hb (e.injective hce ▸ hc), Fin.mk_lt_mk.mpr (by simpa [e] using hlt')⟩
    simp only [Equiv.coe_toEmbedding]
    rw [hfilt, Finset.card_map]
  refine ⟨?_, ?_, hinv⟩
  · rw [hsub_map S, sublistVec_concatFn]
  · rw [hsub_map Sᶜ, hcompl, sublistVec_concatFn, leftPart_compl, rightPart_compl]

private lemma sum_subset_eq_of_list_eq {α R : Type} [CommRing R]
    (A_intra : α → α → R) (G : List α → R) {L₁ L₂ : List α} (h : L₁ = L₂) :
    (∑ S : Finset (Fin L₁.length),
      (-1 : R) ^ subsetInv S * pfaffianList A_intra (sublistVec L₁.get S) *
        G (sublistVec L₁.get Sᶜ)) =
    ∑ S : Finset (Fin L₂.length),
      (-1 : R) ^ subsetInv S * pfaffianList A_intra (sublistVec L₂.get S) *
        G (sublistVec L₂.get Sᶜ) := by
  subst h; rfl

private lemma sum_subset_flatLists {α R : Type} [CommRing R] :
    ∀ {s : ℕ} (Ls : Fin s → List α) (A_intra : α → α → R),
      (∀ (j₁ j₂ : Fin s), j₁ ≠ j₂ → ∀ x ∈ Ls j₁, ∀ y ∈ Ls j₂, A_intra x y = 0) →
      ∀ (G : List α → R),
      ∑ S : Finset (Fin ((List.finRange s).flatMap Ls).length),
        (-1 : R) ^ subsetInv S *
          pfaffianList A_intra (sublistVec ((List.finRange s).flatMap Ls).get S) *
          G (sublistVec ((List.finRange s).flatMap Ls).get Sᶜ) =
      ∑ Ss : ∀ j : Fin s, Finset (Fin (Ls j).length),
        (∏ j : Fin s,
          (-1 : R) ^ subsetInv (Ss j) * pfaffianList A_intra (sublistVec (Ls j).get (Ss j))) *
        G ((List.finRange s).flatMap fun j => sublistVec (Ls j).get (Ss j)ᶜ) := by
  intro s
  induction s with
  | zero =>
    intro Ls A_intra _ G
    have hnil : (List.finRange 0).flatMap Ls = [] := rfl
    rw [sum_subset_eq_of_list_eq A_intra G hnil]
    rw [Finset.sum_eq_single (∅ : Finset (Fin ([] : List α).length))]
    · rw [Finset.sum_eq_single (fun j : Fin 0 => Fin.elim0 j)]
      · have h0 : sublistVec ([] : List α).get (∅ : Finset (Fin ([] : List α).length)) = [] := rfl
        have h1 : sublistVec ([] : List α).get (∅ : Finset (Fin ([] : List α).length))ᶜ = [] := rfl
        rw [h0, h1]
        simp [pfaffianList, subsetInv]
      · intro Ss _ hne; exfalso; apply hne; funext j; exact Fin.elim0 j
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro S _ hne
      exact absurd (Finset.eq_empty_iff_forall_notMem.mpr fun x => Fin.elim0 x) hne
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ s ih =>
    intro Ls A_intra hblock G
    set L₀ : List α := Ls 0
    set Lr : List α := (List.finRange s).flatMap (Ls ∘ Fin.succ)
    have hflat : (List.finRange (s + 1)).flatMap Ls = L₀ ++ Lr := by
      rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]; rfl
    rw [sum_subset_eq_of_list_eq A_intra G hflat]
    let e : Fin (L₀ ++ Lr).length ≃ Fin (L₀.length + Lr.length) :=
      (Fin.castOrderIso List.length_append).toEquiv
    have hbij1 :
        (∑ S : Finset (Fin (L₀ ++ Lr).length),
          (-1 : R) ^ subsetInv S *
            pfaffianList A_intra (sublistVec (L₀ ++ Lr).get S) *
            G (sublistVec (L₀ ++ Lr).get Sᶜ)) =
        ∑ S₀ : Finset (Fin L₀.length), ∑ Sr : Finset (Fin Lr.length),
          (-1 : R) ^ (subsetInv S₀ + subsetInv Sr + Sr.card * S₀ᶜ.card) *
            pfaffianList A_intra (sublistVec L₀.get S₀ ++ sublistVec Lr.get Sr) *
            G (sublistVec L₀.get S₀ᶜ ++ sublistVec Lr.get Srᶜ) := by
      rw [← Fintype.sum_prod_type']
      refine Finset.sum_bij
        (fun S _ => (leftPart (S.map e.toEmbedding), rightPart (S.map e.toEmbedding)))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro S₁ _ S₂ _ heq
        have hL : leftPart (S₁.map e.toEmbedding) = leftPart (S₂.map e.toEmbedding) :=
          congrArg Prod.fst heq
        have hR : rightPart (S₁.map e.toEmbedding) = rightPart (S₂.map e.toEmbedding) :=
          congrArg Prod.snd heq
        apply Finset.map_injective e.toEmbedding
        ext x
        by_cases hlt : x.1 < L₀.length
        · have hx : x = Fin.castAdd Lr.length ⟨x.1, hlt⟩ := Fin.ext rfl
          rw [hx, ← mem_leftPart, ← mem_leftPart, hL]
        · have hx : x = Fin.natAdd L₀.length ⟨x.1 - L₀.length, by omega⟩ :=
            Fin.ext (by simp [Fin.natAdd]; omega)
          rw [hx, ← mem_rightPart, ← mem_rightPart, hR]
      · intro ⟨S₀, Sr⟩ _
        let T : Finset (Fin (L₀.length + Lr.length)) :=
          S₀.image (Fin.castAdd Lr.length) ∪ Sr.image (Fin.natAdd L₀.length)
        refine ⟨T.map e.symm.toEmbedding, Finset.mem_univ _, ?_⟩
        have hTe : (T.map e.symm.toEmbedding).map e.toEmbedding = T := by ext x; simp
        rw [hTe]
        refine Prod.ext ?_ ?_
        · ext i
          simp only [T, mem_leftPart, Finset.mem_union, Finset.mem_image,
            (Fin.castAdd_injective L₀.length Lr.length).eq_iff, exists_eq_right]
          constructor
          · rintro (hi | ⟨j, _, heq⟩)
            · exact hi
            · exfalso; have := congrArg Fin.val heq; simp only [Fin.val_castAdd, Fin.val_natAdd] at this; omega
          · exact Or.inl
        · ext j
          simp only [T, mem_rightPart, Finset.mem_union, Finset.mem_image,
            (Fin.natAdd_injective Lr.length L₀.length).eq_iff, exists_eq_right]
          constructor
          · rintro (⟨i, _, heq⟩ | hj)
            · exfalso; have := congrArg Fin.val heq; simp only [Fin.val_castAdd, Fin.val_natAdd] at this; omega
            · exact hj
          · exact Or.inr
      · intro S _
        have hsp := sublistVec_append_eq L₀ Lr S
        dsimp only at hsp
        rw [hsp.1, hsp.2.1, hsp.2.2, subsetInv_split]
    rw [hbij1]
    have hsplit_term : ∀ (S₀ : Finset (Fin L₀.length)) (Sr : Finset (Fin Lr.length)),
        (-1 : R) ^ (subsetInv S₀ + subsetInv Sr + Sr.card * S₀ᶜ.card) *
          pfaffianList A_intra (sublistVec L₀.get S₀ ++ sublistVec Lr.get Sr) *
          G (sublistVec L₀.get S₀ᶜ ++ sublistVec Lr.get Srᶜ) =
        ((-1 : R) ^ subsetInv S₀ * pfaffianList A_intra (sublistVec L₀.get S₀)) *
          ((-1 : R) ^ subsetInv Sr * pfaffianList A_intra (sublistVec Lr.get Sr) *
            G (sublistVec L₀.get S₀ᶜ ++ sublistVec Lr.get Srᶜ)) := by
      intro S₀ Sr
      have hzero_cross : ∀ x ∈ sublistVec L₀.get S₀, ∀ y ∈ sublistVec Lr.get Sr, A_intra x y = 0 := by
        intro x hx y hy
        rcases sublistVec_mem hx with ⟨i, _, rfl⟩
        rcases sublistVec_mem hy with ⟨j, _, rfl⟩
        have hx0 : L₀.get i ∈ Ls 0 := List.get_mem L₀ i
        have hyr : Lr.get j ∈ Lr := List.get_mem Lr j
        rw [List.mem_flatMap] at hyr
        rcases hyr with ⟨idx, _, hmem⟩
        exact hblock 0 idx.succ (Fin.succ_ne_zero idx).symm _ hx0 _ hmem
      rw [pfaffianList_append_block A_intra _ _ hzero_cross]
      rcases Nat.even_or_odd Sr.card with ⟨k, hk⟩ | hodd
      · have hev : (-1 : R) ^ (Sr.card * S₀ᶜ.card) = 1 := by
          rw [hk, show (k + k) * S₀ᶜ.card = 2 * (k * S₀ᶜ.card) by ring, pow_mul]; simp
        rw [pow_add, pow_add, hev]; ring
      · have hpf0 : pfaffianList A_intra (sublistVec Lr.get Sr) = 0 :=
          pfaffianList_odd_length A_intra _ (by rw [sublistVec_length]; exact hodd)
        rw [hpf0]; ring
    simp_rw [hsplit_term, ← Finset.mul_sum]
    have hblock' : ∀ (j₁ j₂ : Fin s), j₁ ≠ j₂ → ∀ x ∈ (Ls ∘ Fin.succ) j₁, ∀ y ∈ (Ls ∘ Fin.succ) j₂,
        A_intra x y = 0 := fun j₁ j₂ hne => hblock j₁.succ j₂.succ (fun h => hne (Fin.succ_injective _ h))
    have hih_step : ∀ S₀ : Finset (Fin L₀.length),
        (∑ Sr : Finset (Fin Lr.length),
          (-1 : R) ^ subsetInv Sr * pfaffianList A_intra (sublistVec Lr.get Sr) *
            G (sublistVec L₀.get S₀ᶜ ++ sublistVec Lr.get Srᶜ)) =
        ∑ Ssr : ∀ j : Fin s, Finset (Fin (Ls j.succ).length),
          (∏ j : Fin s, (-1 : R) ^ subsetInv (Ssr j) *
            pfaffianList A_intra (sublistVec (Ls j.succ).get (Ssr j))) *
          G (sublistVec L₀.get S₀ᶜ ++
            (List.finRange s).flatMap fun j => sublistVec (Ls j.succ).get (Ssr j)ᶜ) := by
      intro S₀
      exact ih (Ls ∘ Fin.succ) A_intra hblock' (fun L' => G (sublistVec L₀.get S₀ᶜ ++ L'))
    simp_rw [hih_step, Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    let mkSs : Finset (Fin L₀.length) × (∀ j : Fin s, Finset (Fin (Ls j.succ).length)) →
        (∀ j : Fin (s + 1), Finset (Fin (Ls j).length)) :=
      fun p => @Fin.cons s (fun j => Finset (Fin (Ls j).length)) p.1 p.2
    refine Finset.sum_bij (fun p _ => mkSs p) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro p₁ _ p₂ _ heq
      refine Prod.ext ?_ ?_
      · have := congrFun heq 0; simpa [mkSs] using this
      · funext j; have := congrFun heq j.succ; simpa [mkSs] using this
    · intro Ss _
      refine ⟨(Ss 0, fun j => Ss j.succ), Finset.mem_univ _, ?_⟩
      funext j; refine Fin.cases (by simp [mkSs]) (fun i => by simp [mkSs]) j
    · intro p _
      rw [Fin.prod_univ_succ]
      have hflat' :
          ((List.finRange (s + 1)).flatMap fun j => sublistVec (Ls j).get (mkSs p j)ᶜ) =
          sublistVec L₀.get p.1ᶜ ++
            (List.finRange s).flatMap fun j => sublistVec (Ls j.succ).get (p.2 j)ᶜ := by
        rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
        rfl
      rw [hflat']
      simp only [mkSs, Fin.cons_zero, Fin.cons_succ, L₀]
      ring

/-! ### Pullback on a concatenation of `s` clusters and sorting each cluster into `cauchyVerts` -/

private lemma pfaffianList_swap_sublist {α R : Type} [CommRing R] {M : α → α → R}
    (hskew : ∀ x y, M y x = - M x y) {n : ℕ} (L₁ L₂ : List α) (v : Fin n → α)
    {i j : Fin n} (hlt : i < j) :
    pfaffianList M (L₁ ++ List.ofFn (v ∘ Equiv.swap i j) ++ L₂) =
      - pfaffianList M (L₁ ++ List.ofFn v ++ L₂) := by
  have ⟨hv_eq, hsw_eq⟩ := list_ofFn_split_two v hlt
  set Pre : List α := (List.ofFn v).take i.1
  set Mid : List α := ((List.ofFn v).drop (i.1 + 1)).take (j.1 - i.1 - 1)
  set Post : List α := (List.ofFn v).drop (j.1 + 1)
  rw [hv_eq, hsw_eq]
  have h1 : L₁ ++ (Pre ++ v j :: Mid ++ v i :: Post) ++ L₂ =
      (L₁ ++ Pre) ++ v j :: Mid ++ v i :: (Post ++ L₂) := by simp [List.append_assoc]
  have h2 : L₁ ++ (Pre ++ v i :: Mid ++ v j :: Post) ++ L₂ =
      (L₁ ++ Pre) ++ v i :: Mid ++ v j :: (Post ++ L₂) := by simp [List.append_assoc]
  rw [h1, h2]
  have step1 := pfaffianList_swap_elem_list hskew (L₁ ++ Pre) Mid (v i :: (Post ++ L₂)) (v j)
  have step2 := pfaffianList_swap_adj hskew ((L₁ ++ Pre) ++ Mid) (Post ++ L₂) (v j) (v i)
  have step3 := pfaffianList_swap_elem_list hskew (L₁ ++ Pre) Mid (v j :: (Post ++ L₂)) (v i)
  rw [step1, step2, step3]
  ring

private lemma pfaffianList_permute_sublist {α R : Type} [CommRing R] {M : α → α → R}
    (hskew : ∀ x y, M y x = - M x y) {n : ℕ} (L₁ L₂ : List α) (v : Fin n → α)
    (σ : Equiv.Perm (Fin n)) :
    pfaffianList M (L₁ ++ List.ofFn (v ∘ σ) ++ L₂) =
      (Equiv.Perm.sign σ : R) * pfaffianList M (L₁ ++ List.ofFn v ++ L₂) := by
  induction σ using Equiv.Perm.swap_induction_on generalizing v with
  | one => simp
  | swap_mul f x y hne ih =>
    have hcomp : v ∘ (Equiv.swap x y * f) = (v ∘ Equiv.swap x y) ∘ f := rfl
    rw [hcomp, ih (v ∘ Equiv.swap x y)]
    have hswap : pfaffianList M (L₁ ++ List.ofFn (v ∘ Equiv.swap x y) ++ L₂) =
        - pfaffianList M (L₁ ++ List.ofFn v ++ L₂) := by
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact pfaffianList_swap_sublist hskew L₁ L₂ v hlt
      · rw [Equiv.swap_comm]; exact pfaffianList_swap_sublist hskew L₁ L₂ v hlt
    rw [hswap, map_mul, Equiv.Perm.sign_swap hne]
    push_cast; ring

private lemma pfaffianList_permute_flatLists {α R : Type} [CommRing R] {M : α → α → R}
    (hskew : ∀ x y, M y x = - M x y) :
    ∀ {s : ℕ} {d : Fin s → ℕ} (v : ∀ j : Fin s, Fin (d j) → α) (σ : ∀ j : Fin s, Equiv.Perm (Fin (d j))),
      pfaffianList M ((List.finRange s).flatMap fun j => List.ofFn (v j ∘ σ j)) =
        (∏ j : Fin s, (Equiv.Perm.sign (σ j) : R)) *
          pfaffianList M ((List.finRange s).flatMap fun j => List.ofFn (v j)) := by
  intro s d v σ
  suffices hgen : ∀ (pre : List α),
      pfaffianList M (pre ++ (List.finRange s).flatMap fun j => List.ofFn (v j ∘ σ j)) =
        (∏ j : Fin s, (Equiv.Perm.sign (σ j) : R)) *
          pfaffianList M (pre ++ (List.finRange s).flatMap fun j => List.ofFn (v j)) by
    simpa using hgen []
  induction s with
  | zero => intro pre; simp
  | succ s ih =>
    intro pre
    have hL : pre ++ ((List.finRange (s + 1)).flatMap fun j => List.ofFn (v j ∘ σ j)) =
        pre ++ List.ofFn (v 0 ∘ σ 0) ++
          ((List.finRange s).flatMap fun j => List.ofFn (v j.succ ∘ σ j.succ)) := by
      rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map, List.append_assoc]
    have hR : pre ++ ((List.finRange (s + 1)).flatMap fun j => List.ofFn (v j)) =
        (pre ++ List.ofFn (v 0)) ++
          ((List.finRange s).flatMap fun j => List.ofFn (v j.succ)) := by
      rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map, List.append_assoc]
    rw [hL, pfaffianList_permute_sublist hskew pre _ (v 0) (σ 0),
      ih (fun j => v j.succ) (fun j => σ j.succ) (pre ++ List.ofFn (v 0)),
      hR, Fin.prod_univ_succ]
    ring

private lemma sum_pullback_flatLists {K : Type} [Field K] {k : ℕ} :
    ∀ {s : ℕ} (blk : Fin k → Fin s) (p : Fin s → K) (α : Fin k → K) (N : ℕ)
      (Ls' : Fin s → List (Fin k × ℕ)),
      (∀ j : Fin s, ∀ u ∈ Ls' j, blk u.1 = j) →
      let L' := (List.finRange s).flatMap Ls'
      let B_t : (Fin k × ℕ) → (Fin s × Fin (N + 1)) → PowerSeries K := fun u x =>
        if blk u.1 = x.1 then
          PowerSeries.C ((Nat.choose x.2.1 u.2 : K) * (α u.1) ^ (x.2.1 - u.2)) *
            PowerSeries.X ^ (2 * x.2.1 + 1)
        else 0
      ∑ f : Fin L'.length → Fin s × Fin (N + 1),
        (∏ pos : Fin L'.length, B_t (L'.get pos) (f pos)) *
          PowerSeries.C (pfaffianList (cauchyPairEntry p)
            (List.ofFn fun pos => ((f pos).1, (f pos).2.1))) =
      ∑ fs : ∀ j : Fin s, Fin (Ls' j).length → Fin (N + 1),
        (∏ j : Fin s, ∏ r : Fin (Ls' j).length,
          PowerSeries.C ((Nat.choose (fs j r).1 ((Ls' j).get r).2 : K) *
            (α ((Ls' j).get r).1) ^ ((fs j r).1 - ((Ls' j).get r).2)) *
          PowerSeries.X ^ (2 * (fs j r).1 + 1)) *
        PowerSeries.C (pfaffianList (cauchyPairEntry p)
          ((List.finRange s).flatMap fun j => (List.ofFn (fs j)).map fun ℓ => (j, ℓ.1))) := by
  intro s blk p α N Ls' hblk
  dsimp only
  set L' := (List.finRange s).flatMap Ls'
  set B_t : (Fin k × ℕ) → (Fin s × Fin (N + 1)) → PowerSeries K := fun u x =>
    if blk u.1 = x.1 then
      PowerSeries.C ((Nat.choose x.2.1 u.2 : K) * (α u.1) ^ (x.2.1 - u.2)) *
        PowerSeries.X ^ (2 * x.2.1 + 1)
    else 0
  -- First restrict the LHS sum to functions `f` satisfying `(f pos).1 = blk (L'.get pos).1`
  have hrestrict :
      (∑ f : Fin L'.length → Fin s × Fin (N + 1),
        (∏ pos : Fin L'.length, B_t (L'.get pos) (f pos)) *
          PowerSeries.C (pfaffianList (cauchyPairEntry p)
            (List.ofFn fun pos => ((f pos).1, (f pos).2.1)))) =
      ∑ g : Fin L'.length → Fin (N + 1),
        (∏ pos : Fin L'.length,
          PowerSeries.C ((Nat.choose (g pos).1 (L'.get pos).2 : K) *
            (α (L'.get pos).1) ^ ((g pos).1 - (L'.get pos).2)) *
          PowerSeries.X ^ (2 * (g pos).1 + 1)) *
        PowerSeries.C (pfaffianList (cauchyPairEntry p)
          (List.ofFn fun pos => (blk (L'.get pos).1, (g pos).1))) := by
    rw [← Finset.sum_subset (s₁ := Finset.univ.filter
        (fun f : Fin L'.length → Fin s × Fin (N + 1) => ∀ pos, (f pos).1 = blk (L'.get pos).1))
      (Finset.subset_univ _)]
    · refine Finset.sum_bij (fun f _ pos => (f pos).2)
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro f₁ hf₁ f₂ hf₂ heq
        have h1 := (Finset.mem_filter.mp hf₁).2
        have h2 := (Finset.mem_filter.mp hf₂).2
        funext pos
        exact Prod.ext ((h1 pos).trans (h2 pos).symm) (congrFun heq pos)
      · intro g _
        refine ⟨fun pos => (blk (L'.get pos).1, g pos), ?_, rfl⟩
        simp
      · intro f hf
        have h1 := (Finset.mem_filter.mp hf).2
        have hprod : (∏ pos : Fin L'.length, B_t (L'.get pos) (f pos)) =
            ∏ pos : Fin L'.length,
              PowerSeries.C ((Nat.choose (f pos).2.1 (L'.get pos).2 : K) *
                (α (L'.get pos).1) ^ ((f pos).2.1 - (L'.get pos).2)) *
              PowerSeries.X ^ (2 * (f pos).2.1 + 1) := by
          apply Finset.prod_congr rfl; intro pos _
          simp only [B_t, (h1 pos).symm, ↓reduceIte]
        have hlist : (fun pos => ((f pos).1, (f pos).2.1)) =
            (fun pos => (blk (L'.get pos).1, (f pos).2.1)) := by
          funext pos; rw [h1 pos]
        rw [hprod, hlist]
    · intro f _ hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      push Not at hf
      rcases hf with ⟨pos₀, hne⟩
      have h0 : B_t (L'.get pos₀) (f pos₀) = 0 := by
        simp only [B_t, if_neg (Ne.symm hne)]
      rw [Finset.prod_eq_zero (Finset.mem_univ pos₀) h0, zero_mul]
  rw [hrestrict]
  -- Now reindex `g : Fin L'.length → Fin (N + 1)` into `fs : ∀ j : Fin s, Fin (Ls' j).length → Fin (N + 1)`
  -- by a clean induction on `s` (for any fixed `M_entry` and `G_list`)!
  suffices hsplit :
      ∀ {t : ℕ} (Js : Fin t → Fin s) (Ms : Fin t → List (Fin k × ℕ))
        (hMs : ∀ j : Fin t, ∀ u ∈ Ms j, blk u.1 = Js j)
        (pre : List (Fin s × ℕ)),
      let M_all := (List.finRange t).flatMap Ms
      (∑ g : Fin M_all.length → Fin (N + 1),
        (∏ pos : Fin M_all.length,
          PowerSeries.C ((Nat.choose (g pos).1 (M_all.get pos).2 : K) *
            (α (M_all.get pos).1) ^ ((g pos).1 - (M_all.get pos).2)) *
          PowerSeries.X ^ (2 * (g pos).1 + 1)) *
        PowerSeries.C (pfaffianList (cauchyPairEntry p)
          (pre ++ List.ofFn fun pos => (blk (M_all.get pos).1, (g pos).1)))) =
      ∑ fs : ∀ j : Fin t, Fin (Ms j).length → Fin (N + 1),
        (∏ j : Fin t, ∏ r : Fin (Ms j).length,
          PowerSeries.C ((Nat.choose (fs j r).1 ((Ms j).get r).2 : K) *
            (α ((Ms j).get r).1) ^ ((fs j r).1 - ((Ms j).get r).2)) *
          PowerSeries.X ^ (2 * (fs j r).1 + 1)) *
        PowerSeries.C (pfaffianList (cauchyPairEntry p)
          (pre ++ (List.finRange t).flatMap fun j => (List.ofFn (fs j)).map fun ℓ => (Js j, ℓ.1))) by
    simpa [L'] using hsplit id Ls' hblk []
  have hlist_eq : ∀ {L₁ L₂ : List (Fin k × ℕ)} (h : L₁ = L₂) (pre : List (Fin s × ℕ)),
      (∑ g : Fin L₁.length → Fin (N + 1),
        (∏ pos : Fin L₁.length,
          PowerSeries.C ((Nat.choose (g pos).1 (L₁.get pos).2 : K) *
            (α (L₁.get pos).1) ^ ((g pos).1 - (L₁.get pos).2)) *
          PowerSeries.X ^ (2 * (g pos).1 + 1)) *
        PowerSeries.C (pfaffianList (cauchyPairEntry p)
          (pre ++ List.ofFn fun pos => (blk (L₁.get pos).1, (g pos).1)))) =
      ∑ g : Fin L₂.length → Fin (N + 1),
        (∏ pos : Fin L₂.length,
          PowerSeries.C ((Nat.choose (g pos).1 (L₂.get pos).2 : K) *
            (α (L₂.get pos).1) ^ ((g pos).1 - (L₂.get pos).2)) *
          PowerSeries.X ^ (2 * (g pos).1 + 1)) *
        PowerSeries.C (pfaffianList (cauchyPairEntry p)
          (pre ++ List.ofFn fun pos => (blk (L₂.get pos).1, (g pos).1))) := by
    intro L₁ L₂ h pre; subst h; rfl
  intro t
  induction t with
  | zero =>
    intro Js Ms _ pre
    dsimp only
    have hnil : (List.finRange 0).flatMap Ms = [] := rfl
    rw [hlist_eq hnil pre]
    rw [Finset.sum_eq_single (fun pos : Fin ([] : List (Fin k × ℕ)).length => Fin.elim0 pos)]
    · rw [Finset.sum_eq_single (fun j : Fin 0 => Fin.elim0 j)]
      · simp
      · intro fs _ hne; exfalso; apply hne; funext j; exact Fin.elim0 j
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro g _ hne; exfalso; apply hne; funext pos; exact Fin.elim0 pos
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ t ih =>
    intro Js Ms hMs pre
    dsimp only
    set M₀ := Ms 0
    set Mr := (List.finRange t).flatMap (Ms ∘ Fin.succ)
    have hflat : (List.finRange (t + 1)).flatMap Ms = M₀ ++ Mr := by
      rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]; rfl
    rw [hlist_eq hflat pre]
    let e : Fin (M₀ ++ Mr).length ≃ Fin (M₀.length + Mr.length) :=
      (Fin.castOrderIso List.length_append).toEquiv
    have hsplit_pair :
        (∑ g : Fin (M₀ ++ Mr).length → Fin (N + 1),
          (∏ pos : Fin (M₀ ++ Mr).length,
            PowerSeries.C ((Nat.choose (g pos).1 ((M₀ ++ Mr).get pos).2 : K) *
              (α ((M₀ ++ Mr).get pos).1) ^ ((g pos).1 - ((M₀ ++ Mr).get pos).2)) *
            PowerSeries.X ^ (2 * (g pos).1 + 1)) *
          PowerSeries.C (pfaffianList (cauchyPairEntry p)
            (pre ++ List.ofFn fun pos => (blk ((M₀ ++ Mr).get pos).1, (g pos).1)))) =
        ∑ g₀ : Fin M₀.length → Fin (N + 1),
          (∏ r : Fin M₀.length,
            PowerSeries.C ((Nat.choose (g₀ r).1 (M₀.get r).2 : K) *
              (α (M₀.get r).1) ^ ((g₀ r).1 - (M₀.get r).2)) *
            PowerSeries.X ^ (2 * (g₀ r).1 + 1)) *
          (∑ gr : Fin Mr.length → Fin (N + 1),
            (∏ pos : Fin Mr.length,
              PowerSeries.C ((Nat.choose (gr pos).1 (Mr.get pos).2 : K) *
                (α (Mr.get pos).1) ^ ((gr pos).1 - (Mr.get pos).2)) *
              PowerSeries.X ^ (2 * (gr pos).1 + 1)) *
            PowerSeries.C (pfaffianList (cauchyPairEntry p)
              ((pre ++ (List.ofFn g₀).map fun ℓ => (Js 0, ℓ.1)) ++
                List.ofFn fun pos => (blk (Mr.get pos).1, (gr pos).1)))) := by
      simp_rw [Finset.mul_sum]
      rw [← Fintype.sum_prod_type']
      refine Finset.sum_bij
        (fun g _ => (fun r => g (e.symm (Fin.castAdd Mr.length r)),
                     fun r => g (e.symm (Fin.natAdd M₀.length r))))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro g₁ _ g₂ _ heq
        have h1 := congrArg Prod.fst heq
        have h2 := congrArg Prod.snd heq
        funext pos
        have hpos_lt : pos.1 < M₀.length + Mr.length := by simpa [List.length_append] using pos.2
        by_cases hlt : pos.1 < M₀.length
        · have hpos : pos = e.symm (Fin.castAdd Mr.length ⟨pos.1, hlt⟩) := by
            apply e.injective; simp; apply Fin.ext; rfl
          rw [hpos]; exact congrFun h1 ⟨pos.1, hlt⟩
        · have hpos : pos = e.symm (Fin.natAdd M₀.length ⟨pos.1 - M₀.length, by omega⟩) := by
            apply e.injective; simp; apply Fin.ext; simp [e]; omega
          rw [hpos]; exact congrFun h2 ⟨pos.1 - M₀.length, by omega⟩
      · intro ⟨g₀, gr⟩ _
        refine ⟨fun pos => concatFn g₀ gr (e pos), Finset.mem_univ _, ?_⟩
        refine Prod.ext ?_ ?_
        · funext r; simp [concatFn]
        · funext r; simp only [Equiv.apply_symm_apply, concatFn, Fin.val_natAdd,
            show ¬ M₀.length + r.1 < M₀.length by omega, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
      · intro g _
        have hprod :
            (∏ pos : Fin (M₀ ++ Mr).length,
              PowerSeries.C ((Nat.choose (g pos).1 ((M₀ ++ Mr).get pos).2 : K) *
                (α ((M₀ ++ Mr).get pos).1) ^ ((g pos).1 - ((M₀ ++ Mr).get pos).2)) *
              PowerSeries.X ^ (2 * (g pos).1 + 1)) =
            (∏ r : Fin M₀.length,
              PowerSeries.C ((Nat.choose (g (e.symm (Fin.castAdd Mr.length r))).1 (M₀.get r).2 : K) *
                (α (M₀.get r).1) ^ ((g (e.symm (Fin.castAdd Mr.length r))).1 - (M₀.get r).2)) *
              PowerSeries.X ^ (2 * (g (e.symm (Fin.castAdd Mr.length r))).1 + 1)) *
            (∏ r : Fin Mr.length,
              PowerSeries.C ((Nat.choose (g (e.symm (Fin.natAdd M₀.length r))).1 (Mr.get r).2 : K) *
                (α (Mr.get r).1) ^ ((g (e.symm (Fin.natAdd M₀.length r))).1 - (Mr.get r).2)) *
              PowerSeries.X ^ (2 * (g (e.symm (Fin.natAdd M₀.length r))).1 + 1)) := by
          rw [← Equiv.prod_comp e.symm, Fin.prod_univ_add]
          congr 1
          · apply Finset.prod_congr rfl; intro r _
            have hget : (M₀ ++ Mr).get (e.symm (Fin.castAdd Mr.length r)) = M₀.get r := by
              rw [List.get_eq_getElem, List.get_eq_getElem]
              have hval : (e.symm (Fin.castAdd Mr.length r)).1 = r.1 := rfl
              rw [List.getElem_append_left (by rw [hval]; exact r.2)]
              congr 1
            rw [hget]
          · apply Finset.prod_congr rfl; intro r _
            have hget : (M₀ ++ Mr).get (e.symm (Fin.natAdd M₀.length r)) = Mr.get r := by
              rw [List.get_eq_getElem, List.get_eq_getElem]
              have hval : (e.symm (Fin.natAdd M₀.length r)).1 = M₀.length + r.1 := rfl
              rw [List.getElem_append_right (by rw [hval]; omega)]
              congr 1; omega
            rw [hget]
        have hlist :
            (pre ++ List.ofFn fun pos : Fin (M₀ ++ Mr).length => (blk ((M₀ ++ Mr).get pos).1, (g pos).1)) =
            (pre ++ (List.ofFn fun r : Fin M₀.length => g (e.symm (Fin.castAdd Mr.length r))).map
              fun ℓ => (Js 0, ℓ.1)) ++
              List.ofFn fun r : Fin Mr.length => (blk (Mr.get r).1, (g (e.symm (Fin.natAdd M₀.length r))).1) := by
          rw [List.append_assoc]; congr 1
          apply List.ext_getElem
          · simp
          · intro idx hi1 hi2
            simp only [List.getElem_ofFn, List.get_eq_getElem]
            by_cases hlt : idx < M₀.length
            · conv_rhs => rw [List.getElem_append_left (by simp [hlt]), List.getElem_map, List.getElem_ofFn]
              have hget : (M₀ ++ Mr)[idx]'(by simpa using hi1) = M₀[idx]'hlt :=
                List.getElem_append_left hlt
              have hblk0 : blk (M₀[idx]'hlt).1 = Js 0 := hMs 0 _ (List.getElem_mem _)
              have heq_idx : e.symm (Fin.castAdd Mr.length ⟨idx, hlt⟩) = ⟨idx, by simpa using hi1⟩ :=
                Fin.ext rfl
              rw [hget, hblk0, heq_idx]
            · conv_rhs => rw [List.getElem_append_right (by simp [le_of_not_gt hlt]), List.getElem_ofFn]
              simp only [List.length_map, List.length_ofFn]
              have hget : (M₀ ++ Mr)[idx]'(by simpa using hi1) = Mr[idx - M₀.length]'(by
                  simp only [List.length_ofFn, List.length_append] at hi1; omega) :=
                List.getElem_append_right (le_of_not_gt hlt)
              have heq_idx : e.symm (Fin.natAdd M₀.length ⟨idx - M₀.length, by
                  simp only [List.length_ofFn, List.length_append] at hi1; omega⟩) =
                  ⟨idx, by simpa using hi1⟩ := by
                apply Fin.ext; simp [e]; omega
              rw [hget, heq_idx]
        rw [hprod, hlist, mul_assoc]
    rw [hsplit_pair]
    have hih_step : ∀ g₀ : Fin M₀.length → Fin (N + 1),
        (∑ gr : Fin Mr.length → Fin (N + 1),
          (∏ pos : Fin Mr.length,
            PowerSeries.C ((Nat.choose (gr pos).1 (Mr.get pos).2 : K) *
              (α (Mr.get pos).1) ^ ((gr pos).1 - (Mr.get pos).2)) *
            PowerSeries.X ^ (2 * (gr pos).1 + 1)) *
          PowerSeries.C (pfaffianList (cauchyPairEntry p)
            ((pre ++ (List.ofFn g₀).map fun ℓ => (Js 0, ℓ.1)) ++
              List.ofFn fun pos => (blk (Mr.get pos).1, (gr pos).1)))) =
        ∑ fsr : ∀ j : Fin t, Fin (Ms j.succ).length → Fin (N + 1),
          (∏ j : Fin t, ∏ r : Fin (Ms j.succ).length,
            PowerSeries.C ((Nat.choose (fsr j r).1 ((Ms j.succ).get r).2 : K) *
              (α ((Ms j.succ).get r).1) ^ ((fsr j r).1 - ((Ms j.succ).get r).2)) *
            PowerSeries.X ^ (2 * (fsr j r).1 + 1)) *
          PowerSeries.C (pfaffianList (cauchyPairEntry p)
            ((pre ++ (List.ofFn g₀).map fun ℓ => (Js 0, ℓ.1)) ++
              (List.finRange t).flatMap fun j => (List.ofFn (fsr j)).map fun ℓ => (Js j.succ, ℓ.1))) := by
      intro g₀
      exact ih (Js ∘ Fin.succ) (Ms ∘ Fin.succ) (fun j => hMs j.succ)
        (pre ++ (List.ofFn g₀).map fun ℓ => (Js 0, ℓ.1))
    simp_rw [hih_step, Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    let mkFs : (Fin M₀.length → Fin (N + 1)) × (∀ j : Fin t, Fin (Ms j.succ).length → Fin (N + 1)) →
        (∀ j : Fin (t + 1), Fin (Ms j).length → Fin (N + 1)) :=
      fun p => @Fin.cons t (fun j => Fin (Ms j).length → Fin (N + 1)) p.1 p.2
    refine Finset.sum_bij (fun p _ => mkFs p) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro p₁ _ p₂ _ heq
      refine Prod.ext ?_ ?_
      · have := congrFun heq 0; simpa [mkFs] using this
      · funext j; have := congrFun heq j.succ; simpa [mkFs] using this
    · intro fs _
      refine ⟨(fs 0, fun j => fs j.succ), Finset.mem_univ _, ?_⟩
      funext j; refine Fin.cases (by simp [mkFs]) (fun i => by simp [mkFs]) j
    · intro p _
      rw [Fin.prod_univ_succ]
      have hflat' :
          pre ++ ((List.finRange (t + 1)).flatMap fun j => (List.ofFn (mkFs p j)).map fun ℓ => (Js j, ℓ.1)) =
          (pre ++ (List.ofFn p.1).map fun ℓ => (Js 0, ℓ.1)) ++
            (List.finRange t).flatMap fun j => (List.ofFn (p.2 j)).map fun ℓ => (Js j.succ, ℓ.1) := by
        rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map, List.append_assoc]; rfl
      rw [hflat']
      simp only [mkFs, Fin.cons_zero, Fin.cons_succ, M₀]
      ring

/-- Coefficient `[t^{2n}]` of the truncated inter-cluster pullback `A''_{2n}` on `s` clusters equals
the exact sum over `e` (`∑ e_j = 2n`) and `E` of `Pf(C(e; p))_E · ∏_j wedgeCoeff α (Ls' j) (E j)`. -/
private lemma pullback_flatLists_coeff {K : Type} [Field K] {k s : ℕ}
    (blk : Fin k → Fin s) (p : Fin s → K) (α : Fin k → K) (n : ℕ)
    (Ls' : Fin s → List (Fin k × ℕ))
    (hblk : ∀ j : Fin s, ∀ u ∈ Ls' j, blk u.1 = j) :
    let N := 2 * n
    let L' := (List.finRange s).flatMap Ls'
    let B_t : (Fin k × ℕ) → (Fin s × Fin (N + 1)) → PowerSeries K := fun u x =>
      if blk u.1 = x.1 then
        PowerSeries.C ((Nat.choose x.2.1 u.2 : K) * (α u.1) ^ (x.2.1 - u.2)) *
          PowerSeries.X ^ (2 * x.2.1 + 1)
      else 0
    PowerSeries.coeff (2 * n)
      (pfaffianList
        (fun u v => ∑ x : Fin s × Fin (N + 1), ∑ y : Fin s × Fin (N + 1),
          B_t u x * B_t v y * PowerSeries.C (cauchyPairEntry p (x.1, x.2.1) (y.1, y.2.1)))
        L') =
    ∑ e : Fin s → Fin (2 * n + 1),
      if ∑ j : Fin s, (e j).1 = 2 * n then
        ∑ E : ∀ j : Fin s, StrictPart (e j).1,
          pfaffianList (cauchyPairEntry p) (cauchyVerts E) *
            ∏ j : Fin s, wedgeCoeff α (Ls' j) (E j)
      else 0 := by
  dsimp only
  set N := 2 * n
  set L' := (List.finRange s).flatMap Ls'
  set B_t : (Fin k × ℕ) → (Fin s × Fin (N + 1)) → PowerSeries K := fun u x =>
    if blk u.1 = x.1 then
      PowerSeries.C ((Nat.choose x.2.1 u.2 : K) * (α u.1) ^ (x.2.1 - u.2)) *
        PowerSeries.X ^ (2 * x.2.1 + 1)
    else 0
  have hpull :
      pfaffianList
        (fun u v => ∑ x : Fin s × Fin (N + 1), ∑ y : Fin s × Fin (N + 1),
          B_t u x * B_t v y * PowerSeries.C (cauchyPairEntry p (x.1, x.2.1) (y.1, y.2.1)))
        L' =
      ∑ f : Fin L'.length → Fin s × Fin (N + 1),
        (∏ pos : Fin L'.length, B_t (L'.get pos) (f pos)) *
          PowerSeries.C (pfaffianList (cauchyPairEntry p)
            (List.ofFn fun pos => ((f pos).1, (f pos).2.1))) := by
    conv_lhs => rw [← List.ofFn_get L']
    rw [pfaffianList_pullback]
    apply Finset.sum_congr rfl; intro f _
    congr 1
    rw [pfaffianList_map_ringHom (PowerSeries.C : K →+* PowerSeries K)]
    have hmap : List.ofFn (fun pos : Fin L'.length => ((f pos).1, (f pos).2.1)) =
        (List.ofFn f).map (fun x => (x.1, x.2.1)) := by
      simp [List.map_ofFn, Function.comp_def]
    rw [hmap]
    -- `pfaffianList` on `(L.map g)` equals `pfaffianList (M ∘ g)` on `L`
    have hpf_map : ∀ (L₀ : List (Fin s × Fin (N + 1))),
        pfaffianList (fun x y => PowerSeries.C (cauchyPairEntry p (x.1, x.2.1) (y.1, y.2.1))) L₀ =
        pfaffianList (fun x y => PowerSeries.C (cauchyPairEntry p x y))
          (L₀.map fun x => (x.1, x.2.1)) := by
      intro L₀
      induction hm : L₀.length using Nat.strong_induction_on generalizing L₀ with
      | _ m ihm =>
        match L₀ with
        | [] => simp [pfaffianList]
        | [_] => simp [pfaffianList]
        | x :: y :: rest =>
          simp only [List.map_cons, pfaffianList]
          have hlen' : (y :: rest).length = ((y.1, y.2.1) :: rest.map fun z => (z.1, z.2.1)).length := by simp
          refine Finset.sum_equiv (Fin.castOrderIso hlen').toEquiv (fun _ => by simp) ?_
          intro idx _
          have hget : ((y.1, y.2.1) :: rest.map fun z => (z.1, z.2.1)).get ((Fin.castOrderIso hlen').toEquiv idx) =
              (((y :: rest).get idx).1, ((y :: rest).get idx).2.1) := by
            rw [List.get_eq_getElem, List.get_eq_getElem]
            change ((y :: rest).map fun z => (z.1, z.2.1))[idx.1]'(by simpa using idx.2) = _
            exact List.getElem_map (f := fun z : Fin s × Fin (N + 1) => (z.1, z.2.1))
          have her : ((y.1, y.2.1) :: rest.map fun z => (z.1, z.2.1)).eraseIdx ((Fin.castOrderIso hlen').toEquiv idx).1 =
              ((y :: rest).eraseIdx idx.1).map fun z => (z.1, z.2.1) := by
            change ((y :: rest).map fun z => (z.1, z.2.1)).eraseIdx idx.1 = _
            rw [List.eraseIdx_map]
          have hlt_m : ((y :: rest).eraseIdx idx.1).length < m := by
            rw [List.length_eraseIdx, if_pos idx.2, ← hm]; simp
          rw [hget, her, ihm _ hlt_m _ rfl]; rfl
    exact hpf_map (List.ofFn f)
  rw [hpull, sum_pullback_flatLists blk p α N Ls' hblk, map_sum]
  -- Evaluate `PowerSeries.coeff (2 * n)` of each `fs` term
  have hcoeff_fs : ∀ fs : ∀ j : Fin s, Fin (Ls' j).length → Fin (N + 1),
      PowerSeries.coeff (2 * n)
        ((∏ j : Fin s, ∏ r : Fin (Ls' j).length,
          PowerSeries.C ((Nat.choose (fs j r).1 ((Ls' j).get r).2 : K) *
            (α ((Ls' j).get r).1) ^ ((fs j r).1 - ((Ls' j).get r).2)) *
          PowerSeries.X ^ (2 * (fs j r).1 + 1)) *
        PowerSeries.C (pfaffianList (cauchyPairEntry p)
          ((List.finRange s).flatMap fun j => (List.ofFn (fs j)).map fun ℓ => (j, ℓ.1)))) =
      if ∑ j : Fin s, ∑ r : Fin (Ls' j).length, (2 * (fs j r).1 + 1) = 2 * n then
        (∏ j : Fin s, ∏ r : Fin (Ls' j).length,
          (Nat.choose (fs j r).1 ((Ls' j).get r).2 : K) *
            (α ((Ls' j).get r).1) ^ ((fs j r).1 - ((Ls' j).get r).2)) *
        pfaffianList (cauchyPairEntry p)
          ((List.finRange s).flatMap fun j => (List.ofFn (fs j)).map fun ℓ => (j, ℓ.1))
      else 0 := by
    intro fs
    have hprod_C_X :
        (∏ j : Fin s, ∏ r : Fin (Ls' j).length,
          PowerSeries.C ((Nat.choose (fs j r).1 ((Ls' j).get r).2 : K) *
            (α ((Ls' j).get r).1) ^ ((fs j r).1 - ((Ls' j).get r).2)) *
          PowerSeries.X ^ (2 * (fs j r).1 + 1)) =
        PowerSeries.C (∏ j : Fin s, ∏ r : Fin (Ls' j).length,
          (Nat.choose (fs j r).1 ((Ls' j).get r).2 : K) *
            (α ((Ls' j).get r).1) ^ ((fs j r).1 - ((Ls' j).get r).2)) *
        PowerSeries.X ^ (∑ j : Fin s, ∑ r : Fin (Ls' j).length, (2 * (fs j r).1 + 1)) := by
      have hinner : ∀ j : Fin s,
          (∏ r : Fin (Ls' j).length,
            PowerSeries.C ((Nat.choose (fs j r).1 ((Ls' j).get r).2 : K) *
              (α ((Ls' j).get r).1) ^ ((fs j r).1 - ((Ls' j).get r).2)) *
            PowerSeries.X ^ (2 * (fs j r).1 + 1)) =
          PowerSeries.C (∏ r : Fin (Ls' j).length,
            (Nat.choose (fs j r).1 ((Ls' j).get r).2 : K) *
              (α ((Ls' j).get r).1) ^ ((fs j r).1 - ((Ls' j).get r).2)) *
          PowerSeries.X ^ (∑ r : Fin (Ls' j).length, (2 * (fs j r).1 + 1)) := by
        intro j
        rw [Finset.prod_mul_distrib, map_prod, Finset.prod_pow_eq_pow_sum]
      simp_rw [hinner]
      rw [Finset.prod_mul_distrib, map_prod, Finset.prod_pow_eq_pow_sum]
    rw [hprod_C_X, mul_comm (PowerSeries.C _) (PowerSeries.X ^ _), mul_assoc,
      ← map_mul, mul_comm (PowerSeries.X ^ _), PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    split_ifs with h1 h2
    · rw [mul_one]
    · omega
    · omega
    · rw [mul_zero]
  rw [Finset.sum_congr rfl fun fs _ => hcoeff_fs fs]
  -- Drop non-injective `fs` (since if `fs j₀` is not injective, the flatMap list has a duplicate `(j₀, ℓ)`)
  have hkill_noninj : ∀ fs : ∀ j : Fin s, Fin (Ls' j).length → Fin (N + 1),
      (¬ ∀ j : Fin s, Function.Injective (fs j)) →
      pfaffianList (cauchyPairEntry p)
        ((List.finRange s).flatMap fun j => (List.ofFn (fs j)).map fun ℓ => (j, ℓ.1)) = 0 := by
    intro fs hnot
    push Not at hnot
    rcases hnot with ⟨j₀, hni⟩
    unfold Function.Injective at hni
    push Not at hni
    rcases hni with ⟨r₁, r₂, heq, hne⟩
    set L_fs := (List.finRange s).flatMap fun j => (List.ofFn (fs j)).map fun ℓ => (j, ℓ.1)
    rw [← List.ofFn_get L_fs]
    apply pfaffianList_zero_of_not_injective (cauchyPairEntry_diag p) (cauchyPairEntry_skew p)
    intro hinj_all
    -- Find two distinct positions in `L_fs` corresponding to `(j₀, r₁)` and `(j₀, r₂)`
    have hsplit_fin : List.finRange s =
        (List.finRange s).take j₀.1 ++ j₀ :: (List.finRange s).drop (j₀.1 + 1) := by
      conv_lhs => rw [← List.take_append_drop j₀.1 (List.finRange s)]
      rw [List.drop_eq_getElem_cons (by simp)]
      simp
    set pre := ((List.finRange s).take j₀.1).flatMap fun j => (List.ofFn (fs j)).map fun ℓ => (j, ℓ.1)
    set mid := (List.ofFn (fs j₀)).map fun ℓ => (j₀, ℓ.1)
    set post := ((List.finRange s).drop (j₀.1 + 1)).flatMap fun j => (List.ofFn (fs j)).map fun ℓ => (j, ℓ.1)
    have hL_eq : L_fs = pre ++ mid ++ post := by
      simp only [L_fs, pre, mid, post]
      conv_lhs => rw [hsplit_fin]
      simp [List.flatMap_append, List.flatMap_cons, List.append_assoc]
    have hlen_mid : mid.length = (Ls' j₀).length := by simp [mid]
    have hp1_lt : pre.length + r₁.1 < L_fs.length := by
      rw [hL_eq, List.length_append, List.length_append, hlen_mid]; omega
    have hp2_lt : pre.length + r₂.1 < L_fs.length := by
      rw [hL_eq, List.length_append, List.length_append, hlen_mid]; omega
    have hget_at : ∀ r : Fin (Ls' j₀).length,
        L_fs.get ⟨pre.length + r.1, by rw [hL_eq, List.length_append, List.length_append, hlen_mid]; omega⟩ =
        (j₀, (fs j₀ r).1) := by
      intro r
      rw [List.get_eq_getElem]
      have h1 : L_fs[pre.length + r.1]'(by rw [hL_eq, List.length_append, List.length_append, hlen_mid]; omega) =
          (pre ++ mid ++ post)[pre.length + r.1]'(by rw [List.length_append, List.length_append, hlen_mid]; omega) := by
        simp only [hL_eq]
      rw [h1, List.getElem_append_left (by rw [List.length_append, hlen_mid]; omega),
        List.getElem_append_right (by omega)]
      simp [mid]
    have heq_get : L_fs.get ⟨pre.length + r₁.1, hp1_lt⟩ = L_fs.get ⟨pre.length + r₂.1, hp2_lt⟩ := by
      rw [hget_at r₁, hget_at r₂, heq]
    have hpos_eq := hinj_all heq_get
    have hval := congrArg Fin.val hpos_eq
    dsimp at hval
    exact hne (Fin.ext (by omega))
  -- Restrict LHS to injective `fs` with total energy `2 * n`
  set GoodFS : Finset (∀ j : Fin s, Fin (Ls' j).length → Fin (N + 1)) :=
    Finset.univ.filter fun fs =>
      (∀ j : Fin s, Function.Injective (fs j)) ∧
      ∑ j : Fin s, ∑ r : Fin (Ls' j).length, (2 * (fs j r).1 + 1) = 2 * n
  have hLHS_good :
      (∑ fs : ∀ j : Fin s, Fin (Ls' j).length → Fin (N + 1),
        if ∑ j : Fin s, ∑ r : Fin (Ls' j).length, (2 * (fs j r).1 + 1) = 2 * n then
          (∏ j : Fin s, ∏ r : Fin (Ls' j).length,
            (Nat.choose (fs j r).1 ((Ls' j).get r).2 : K) *
              (α ((Ls' j).get r).1) ^ ((fs j r).1 - ((Ls' j).get r).2)) *
          pfaffianList (cauchyPairEntry p)
            ((List.finRange s).flatMap fun j => (List.ofFn (fs j)).map fun ℓ => (j, ℓ.1))
        else 0) =
      ∑ fs ∈ GoodFS,
        (∏ j : Fin s, ∏ r : Fin (Ls' j).length,
          (Nat.choose (fs j r).1 ((Ls' j).get r).2 : K) *
            (α ((Ls' j).get r).1) ^ ((fs j r).1 - ((Ls' j).get r).2)) *
        pfaffianList (cauchyPairEntry p)
          ((List.finRange s).flatMap fun j => (List.ofFn (fs j)).map fun ℓ => (j, ℓ.1)) := by
    rw [← Finset.sum_subset (Finset.subset_univ GoodFS)]
    · apply Finset.sum_congr rfl; intro fs hfs
      rw [if_pos (Finset.mem_filter.mp hfs).2.2]
    · intro fs _ hnot
      simp only [GoodFS, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hnot
      split_ifs with heq
      · have hni : ¬ ∀ j : Fin s, Function.Injective (fs j) := fun hi => hnot hi heq
        rw [hkill_noninj fs hni, mul_zero]
      · rfl
  rw [hLHS_good]
  have list_getD_eq : ∀ (l : List ℕ) {i : ℕ} (hi : i < l.length), l.getD i 0 = l[i]'hi := by
    intro l i hi; simp [List.getD, List.getElem?_eq_getElem hi]
  -- Helper: expand `wedgeCoeff α L₀ E` as sum over `Perm (Fin L₀.length)` when `L₀.length = E.1.card`
  have hwc_expand : ∀ (L₀ : List (Fin k × ℕ)) (e₀ : ℕ) (E₀ : StrictPart e₀)
      (hlen : L₀.length = E₀.1.card),
      wedgeCoeff α L₀ E₀ =
        ∑ σ : Equiv.Perm (Fin L₀.length),
          (Equiv.Perm.sign σ : K) *
            ∏ r : Fin L₀.length,
              (Nat.choose ((E₀.1.sort (· ≤ ·))[(σ r).1]'(by rw [Finset.length_sort, ← hlen]; exact (σ r).2))
                (L₀.get r).2 : K) *
              (α (L₀.get r).1) ^
                ((E₀.1.sort (· ≤ ·))[(σ r).1]'(by rw [Finset.length_sort, ← hlen]; exact (σ r).2) -
                  (L₀.get r).2) := by
    intro L₀ e₀ E₀ hlen
    unfold wedgeCoeff
    rw [dif_pos hlen, ← Matrix.det_transpose, Matrix.det_apply]
    let eqv : Fin E₀.1.card ≃ Fin L₀.length := (Fin.castOrderIso hlen.symm).toEquiv
    refine Finset.sum_bij (fun τ _ => eqv.symm.trans (τ.trans eqv))
      (fun _ _ => Finset.mem_univ _)
      (fun τ₁ _ τ₂ _ h => by
        ext x
        have := congrArg (fun f : Equiv.Perm (Fin L₀.length) => eqv.symm (f (eqv x))) h
        exact congrArg Fin.val (by simpa using this))
      (fun σ _ => ⟨eqv.trans (σ.trans eqv.symm), Finset.mem_univ _, by ext x; simp⟩)
      ?_
    intro τ _
    have hsign : Equiv.Perm.sign (eqv.symm.trans (τ.trans eqv)) = Equiv.Perm.sign τ := by
      have hconj : eqv.symm.trans (τ.trans eqv) = Equiv.permCongr eqv τ := by ext x; rfl
      rw [hconj, Equiv.Perm.sign_permCongr]
    rw [hsign, Units.smul_def, zsmul_eq_mul]
    congr 1
    rw [← Equiv.prod_comp eqv]
    apply Finset.prod_congr rfl
    intro r _
    simp only [Matrix.transpose_apply, Matrix.of_apply, List.get_eq_getElem]
    have h1 : (eqv r).1 = r.1 := rfl
    have h2 : ((eqv.symm.trans (τ.trans eqv)) (eqv r)).1 = (τ r).1 := by
      simp [eqv]
    simp only [h1, h2]
  -- Expand RHS over `(e, E, σ)` using `hwc_expand`
  set GoodPair : Finset (Σ e : Fin s → Fin (2 * n + 1), ∀ j : Fin s, StrictPart (e j).1) :=
    (Finset.univ.filter fun e : Fin s → Fin (2 * n + 1) => ∑ j : Fin s, (e j).1 = 2 * n).sigma
      (fun e => (Finset.univ : Finset (∀ j : Fin s, StrictPart (e j).1)).filter
        fun E => ∀ j : Fin s, (Ls' j).length = (E j).1.card)
  have hRHS_eq :
      (∑ e : Fin s → Fin (2 * n + 1),
        if ∑ j : Fin s, (e j).1 = 2 * n then
          ∑ E : ∀ j : Fin s, StrictPart (e j).1,
            pfaffianList (cauchyPairEntry p) (cauchyVerts E) *
              ∏ j : Fin s, wedgeCoeff α (Ls' j) (E j)
        else 0) =
      ∑ t ∈ GoodPair, ∑ σ : ∀ j : Fin s, Equiv.Perm (Fin (Ls' j).length),
        (∏ j : Fin s, ∏ r : Fin (Ls' j).length,
          (Nat.choose (((t.2 j).1.sort (· ≤ ·)).getD (σ j r).1 0) ((Ls' j).get r).2 : K) *
            (α ((Ls' j).get r).1) ^
              (((t.2 j).1.sort (· ≤ ·)).getD (σ j r).1 0 - ((Ls' j).get r).2)) *
        ((∏ j : Fin s, (Equiv.Perm.sign (σ j) : K)) *
          pfaffianList (cauchyPairEntry p) (cauchyVerts t.2)) := by
    rw [← Finset.sum_filter]
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro e _
    -- Drop `E` where some `(Ls' j).length ≠ (E j).1.card` (since `wedgeCoeff = 0`)
    rw [← Finset.sum_subset (Finset.filter_subset
      (fun E : ∀ j : Fin s, StrictPart (e j).1 => ∀ j : Fin s, (Ls' j).length = (E j).1.card) Finset.univ)]
    · apply Finset.sum_congr rfl
      intro E hE
      have hlen : ∀ j : Fin s, (Ls' j).length = (E j).1.card := (Finset.mem_filter.mp hE).2
      have hprod_wc :
          (∏ j : Fin s, wedgeCoeff α (Ls' j) (E j)) =
          ∑ σ : ∀ j : Fin s, Equiv.Perm (Fin (Ls' j).length),
            ∏ j : Fin s,
              (Equiv.Perm.sign (σ j) : K) *
                ∏ r : Fin (Ls' j).length,
                  (Nat.choose (((E j).1.sort (· ≤ ·)).getD (σ j r).1 0) ((Ls' j).get r).2 : K) *
                    (α ((Ls' j).get r).1) ^
                      (((E j).1.sort (· ≤ ·)).getD (σ j r).1 0 - ((Ls' j).get r).2) := by
        have h1 : ∀ j : Fin s, wedgeCoeff α (Ls' j) (E j) =
            ∑ σ_j : Equiv.Perm (Fin (Ls' j).length),
              (Equiv.Perm.sign σ_j : K) *
                ∏ r : Fin (Ls' j).length,
                  (Nat.choose (((E j).1.sort (· ≤ ·)).getD (σ_j r).1 0) ((Ls' j).get r).2 : K) *
                    (α ((Ls' j).get r).1) ^
                      (((E j).1.sort (· ≤ ·)).getD (σ_j r).1 0 - ((Ls' j).get r).2) := by
          intro j
          rw [hwc_expand (Ls' j) (e j).1 (E j) (hlen j)]
          apply Finset.sum_congr rfl; intro σ_j _
          congr 1
          apply Finset.prod_congr rfl; intro r _
          have hlt_s : (σ_j r).1 < ((E j).1.sort (· ≤ ·)).length := by
            rw [Finset.length_sort, ← hlen j]; exact (σ_j r).2
          rw [list_getD_eq _ hlt_s]
        simp_rw [h1]
        rw [Fintype.prod_sum]
      rw [hprod_wc, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro σ _
      rw [Finset.prod_mul_distrib]; ring
    · intro E _ hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      push Not at hnot
      rcases hnot with ⟨j₀, hne⟩
      have h0 : wedgeCoeff α (Ls' j₀) (E j₀) = 0 := by unfold wedgeCoeff; rw [dif_neg hne]
      rw [Finset.prod_eq_zero (Finset.mem_univ j₀) h0, mul_zero]
  rw [hRHS_eq, Finset.sum_sigma']
  -- Bijection between `GoodFS` and `GoodPair ×ˢ (∀ j, Perm (Fin (Ls' j).length))`
  symm
  refine Finset.sum_bij
    (fun (q : Σ _ : (Σ e : Fin s → Fin (2 * n + 1), ∀ j : Fin s, StrictPart (e j).1),
              ∀ j : Fin s, Equiv.Perm (Fin (Ls' j).length)) hq =>
      fun j r =>
        ⟨((q.1.2 j).1.sort (· ≤ ·)).getD (q.2 j r).1 0, by
          have hmem_pair := (Finset.mem_sigma.mp hq).1
          have hsum_e : ∑ j' : Fin s, (q.1.1 j').1 = 2 * n :=
            (Finset.mem_filter.mp (Finset.mem_sigma.mp hmem_pair).1).2
          have hlen_j : (Ls' j).length = (q.1.2 j).1.card :=
            (Finset.mem_filter.mp (Finset.mem_sigma.mp hmem_pair).2).2 j
          have hlt_s : (q.2 j r).1 < ((q.1.2 j).1.sort (· ≤ ·)).length := by
            rw [Finset.length_sort, ← hlen_j]; exact (q.2 j r).2
          rw [list_getD_eq _ hlt_s]
          have hg_mem : ((q.1.2 j).1.sort (· ≤ ·))[(q.2 j r).1]'hlt_s ∈ (q.1.2 j).1 :=
            (Finset.mem_sort _).mp (List.getElem_mem _)
          have hle1 : 2 * ((q.1.2 j).1.sort (· ≤ ·))[(q.2 j r).1]'hlt_s + 1 ≤ (q.1.1 j).1 :=
            calc 2 * ((q.1.2 j).1.sort (· ≤ ·))[(q.2 j r).1]'hlt_s + 1
                ≤ ∑ g ∈ (q.1.2 j).1, (2 * g + 1) :=
                  Finset.single_le_sum (f := fun g => 2 * g + 1) (fun _ _ => Nat.zero_le _) hg_mem
              _ = (q.1.1 j).1 := (q.1.2 j).2
          have hle2 : (q.1.1 j).1 ≤ 2 * n :=
            calc (q.1.1 j).1
                ≤ ∑ j' : Fin s, (q.1.1 j').1 :=
                  Finset.single_le_sum (f := fun j' => (q.1.1 j').1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
              _ = 2 * n := hsum_e
          omega⟩)
    ?_ ?_ ?_ ?_
  · -- Maps into `GoodFS`
    intro q hq
    have hmem_pair := (Finset.mem_sigma.mp hq).1
    have hsum_e : ∑ j : Fin s, (q.1.1 j).1 = 2 * n :=
      (Finset.mem_filter.mp (Finset.mem_sigma.mp hmem_pair).1).2
    have hlen : ∀ j : Fin s, (Ls' j).length = (q.1.2 j).1.card :=
      (Finset.mem_filter.mp (Finset.mem_sigma.mp hmem_pair).2).2
    simp only [GoodFS, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · intro j r₁ r₂ heq
      have hval := congrArg Fin.val heq
      dsimp only at hval
      have hlt1 : (q.2 j r₁).1 < ((q.1.2 j).1.sort (· ≤ ·)).length := by
        rw [Finset.length_sort, ← hlen j]; exact (q.2 j r₁).2
      have hlt2 : (q.2 j r₂).1 < ((q.1.2 j).1.sort (· ≤ ·)).length := by
        rw [Finset.length_sort, ← hlen j]; exact (q.2 j r₂).2
      rw [list_getD_eq _ hlt1, list_getD_eq _ hlt2] at hval
      have hnd := Finset.sort_nodup (q.1.2 j).1 (· ≤ ·)
      have hinj := List.nodup_iff_injective_getElem.mp hnd
      have hidx := hinj (a₁ := ⟨(q.2 j r₁).1, hlt1⟩) (a₂ := ⟨(q.2 j r₂).1, hlt2⟩) hval
      exact (q.2 j).injective (Fin.ext (Fin.mk.inj hidx))
    · refine Eq.trans ?_ hsum_e
      apply Finset.sum_congr rfl
      intro j _
      conv_rhs => rw [← (q.1.2 j).2]
      have himg : (q.1.2 j).1 = Finset.univ.image (fun r : Fin (Ls' j).length =>
          ((q.1.2 j).1.sort (· ≤ ·)).getD (q.2 j r).1 0) := by
        ext g
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · intro hg
          have hg_sort : g ∈ (q.1.2 j).1.sort (· ≤ ·) := (Finset.mem_sort _).mpr hg
          rcases List.mem_iff_getElem.mp hg_sort with ⟨idx, hidx, rfl⟩
          have hidx' : idx < (Ls' j).length := by rw [hlen j]; simpa [Finset.length_sort] using hidx
          refine ⟨(q.2 j).symm ⟨idx, hidx'⟩, ?_⟩
          have hlt_s : (q.2 j ((q.2 j).symm ⟨idx, hidx'⟩)).1 < ((q.1.2 j).1.sort (· ≤ ·)).length := by
            simpa using hidx
          rw [list_getD_eq _ hlt_s]
          simp
        · rintro ⟨r, rfl⟩
          have hlt_s : (q.2 j r).1 < ((q.1.2 j).1.sort (· ≤ ·)).length := by
            rw [Finset.length_sort, ← hlen j]; exact (q.2 j r).2
          rw [list_getD_eq _ hlt_s]
          exact (Finset.mem_sort _).mp (List.getElem_mem _)
      conv_rhs => rw [himg]
      rw [Finset.sum_image]
      intro r₁ _ r₂ _ heq
      have hlt1 : (q.2 j r₁).1 < ((q.1.2 j).1.sort (· ≤ ·)).length := by
        rw [Finset.length_sort, ← hlen j]; exact (q.2 j r₁).2
      have hlt2 : (q.2 j r₂).1 < ((q.1.2 j).1.sort (· ≤ ·)).length := by
        rw [Finset.length_sort, ← hlen j]; exact (q.2 j r₂).2
      dsimp only at heq
      rw [list_getD_eq _ hlt1, list_getD_eq _ hlt2] at heq
      have hnd := Finset.sort_nodup (q.1.2 j).1 (· ≤ ·)
      have hinj := List.nodup_iff_injective_getElem.mp hnd
      have hidx := hinj (a₁ := ⟨(q.2 j r₁).1, hlt1⟩) (a₂ := ⟨(q.2 j r₂).1, hlt2⟩) heq
      exact (q.2 j).injective (Fin.ext (Fin.mk.inj hidx))
  · -- Injectivity of the bijection
    intro q₁ hq₁ q₂ hq₂ heq
    have hp1 := (Finset.mem_sigma.mp hq₁).1
    have hp2 := (Finset.mem_sigma.mp hq₂).1
    have hlen1 : ∀ j, (Ls' j).length = (q₁.1.2 j).1.card := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp1).2).2
    have hlen2 : ∀ j, (Ls' j).length = (q₂.1.2 j).1.card := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp2).2).2
    have hpt : ∀ j r,
        ((q₁.1.2 j).1.sort (· ≤ ·)).getD (q₁.2 j r).1 0 =
        ((q₂.1.2 j).1.sort (· ≤ ·)).getD (q₂.2 j r).1 0 := by
      intro j r
      have := congrArg Fin.val (congrFun (congrFun heq j) r)
      exact this
    have hset : ∀ j, (q₁.1.2 j).1 = (q₂.1.2 j).1 := by
      intro j
      ext g
      constructor
      · intro hg
        rcases List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hg) with ⟨idx, hidx, hge⟩
        have hidx' : idx < (Ls' j).length := by rw [hlen1 j, ← Finset.length_sort (r := (· ≤ ·))]; exact hidx
        let r := (q₁.2 j).symm ⟨idx, hidx'⟩
        have h1 := hpt j r
        have hlt1 : (q₁.2 j r).1 < ((q₁.1.2 j).1.sort (· ≤ ·)).length := by
          have hr_eq : (q₁.2 j r).1 = idx := by simp [r]
          rw [hr_eq]; exact hidx
        have hlt2 : (q₂.2 j r).1 < ((q₂.1.2 j).1.sort (· ≤ ·)).length := by
          rw [Finset.length_sort, ← hlen2 j]; exact (q₂.2 j r).2
        rw [list_getD_eq _ hlt1, list_getD_eq _ hlt2] at h1
        have h1' : g = ((q₂.1.2 j).1.sort (· ≤ ·))[(q₂.2 j r).1]'hlt2 := by
          rw [← hge]; simpa [r] using h1
        rw [h1']
        exact (Finset.mem_sort _).mp (List.getElem_mem _)
      · intro hg
        rcases List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hg) with ⟨idx, hidx, hge⟩
        have hidx' : idx < (Ls' j).length := by rw [hlen2 j, ← Finset.length_sort (r := (· ≤ ·))]; exact hidx
        let r := (q₂.2 j).symm ⟨idx, hidx'⟩
        have h1 := (hpt j r).symm
        have hlt2 : (q₂.2 j r).1 < ((q₂.1.2 j).1.sort (· ≤ ·)).length := by
          have hr_eq : (q₂.2 j r).1 = idx := by simp [r]
          rw [hr_eq]; exact hidx
        have hlt1 : (q₁.2 j r).1 < ((q₁.1.2 j).1.sort (· ≤ ·)).length := by
          rw [Finset.length_sort, ← hlen1 j]; exact (q₁.2 j r).2
        rw [list_getD_eq _ hlt2, list_getD_eq _ hlt1] at h1
        have h1' : g = ((q₁.1.2 j).1.sort (· ≤ ·))[(q₁.2 j r).1]'hlt1 := by
          rw [← hge]; simpa [r] using h1
        rw [h1']
        exact (Finset.mem_sort _).mp (List.getElem_mem _)
    have he_eq : q₁.1.1 = q₂.1.1 := by
      funext j; apply Fin.ext
      rw [← (q₁.1.2 j).2, ← (q₂.1.2 j).2, hset j]
    have hE_eq : q₁.1 = q₂.1 := by
      cases q₁ with | mk p₁ σ₁ =>
      cases q₂ with | mk p₂ σ₂ =>
      cases p₁ with | mk e₁ E₁ =>
      cases p₂ with | mk e₂ E₂ =>
      dsimp only at he_eq hset
      subst he_eq
      exact Sigma.ext rfl (heq_of_eq (funext fun j => Subtype.ext (hset j)))
    have hσ_eq : q₁.2 = q₂.2 := by
      funext j; ext r
      have h1 := hpt j r
      have hlt1 : (q₁.2 j r).1 < ((q₁.1.2 j).1.sort (· ≤ ·)).length := by
        rw [Finset.length_sort, ← hlen1 j]; exact (q₁.2 j r).2
      have hlt2 : (q₂.2 j r).1 < ((q₂.1.2 j).1.sort (· ≤ ·)).length := by
        rw [Finset.length_sort, ← hlen2 j]; exact (q₂.2 j r).2
      rw [list_getD_eq _ hlt1, list_getD_eq _ hlt2] at h1
      have hlt2' : (q₂.2 j r).1 < ((q₁.1.2 j).1.sort (· ≤ ·)).length := by
        rw [hset j]; exact hlt2
      have h1' : ((q₁.1.2 j).1.sort (· ≤ ·))[(q₁.2 j r).1]'hlt1 =
          ((q₁.1.2 j).1.sort (· ≤ ·))[(q₂.2 j r).1]'hlt2' := by
        simpa [hset j] using h1
      have hnd := Finset.sort_nodup (q₁.1.2 j).1 (· ≤ ·)
      have hinj := List.nodup_iff_injective_getElem.mp hnd
      exact Fin.mk.inj (hinj (a₁ := ⟨(q₁.2 j r).1, hlt1⟩) (a₂ := ⟨(q₂.2 j r).1, hlt2'⟩) h1')
    exact Sigma.ext hE_eq (heq_of_eq hσ_eq)
  · -- Surjectivity onto `GoodFS`
    intro fs hfs
    have hinj : ∀ j, Function.Injective (fs j) := (Finset.mem_filter.mp hfs).2.1
    have htot : ∑ j : Fin s, ∑ r : Fin (Ls' j).length, (2 * (fs j r).1 + 1) = 2 * n :=
      (Finset.mem_filter.mp hfs).2.2
    let T : Fin s → Finset ℕ := fun j => Finset.univ.image (fun r => (fs j r).1)
    have hT_card : ∀ j, (T j).card = (Ls' j).length := by
      intro j
      rw [Finset.card_image_of_injective _ (fun r₁ r₂ h => hinj j (Fin.ext h))]
      simp
    have hT_sum : ∀ j, ∑ g ∈ T j, (2 * g + 1) = ∑ r : Fin (Ls' j).length, (2 * (fs j r).1 + 1) := by
      intro j
      exact Finset.sum_image (fun r₁ _ r₂ _ h => hinj j (Fin.ext h))
    let e : Fin s → Fin (2 * n + 1) := fun j =>
      ⟨∑ g ∈ T j, (2 * g + 1), by
        have hle : ∑ g ∈ T j, (2 * g + 1) ≤ 2 * n := by
          rw [← htot]
          simpa [hT_sum] using Finset.single_le_sum
            (f := fun j' => ∑ r : Fin (Ls' j').length, (2 * (fs j' r).1 + 1))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        omega⟩
    let E : ∀ j : Fin s, StrictPart (e j).1 := fun j => ⟨T j, rfl⟩
    have hbij_j : ∀ j : Fin s, ∃ σ_j : Equiv.Perm (Fin (Ls' j).length),
        ∀ r : Fin (Ls' j).length, ((T j).sort (· ≤ ·)).getD (σ_j r).1 0 = (fs j r).1 := by
      intro j
      let sortFn : Fin (Ls' j).length → ℕ := fun idx =>
        ((T j).sort (· ≤ ·))[idx.1]'(by rw [Finset.length_sort, hT_card j]; exact idx.2)
      have hsort_inj : Function.Injective sortFn := by
        intro a b hab
        have hnd := Finset.sort_nodup (T j) (· ≤ ·)
        have hi := List.nodup_iff_injective_getElem.mp hnd
        exact Fin.ext (Fin.mk.inj (hi (a₁ := ⟨a.1, by rw [Finset.length_sort, hT_card j]; exact a.2⟩)
          (a₂ := ⟨b.1, by rw [Finset.length_sort, hT_card j]; exact b.2⟩) hab))
      have hex_pos : ∀ r : Fin (Ls' j).length, ∃ idx : Fin (Ls' j).length, sortFn idx = (fs j r).1 := by
        intro r
        have hmem : (fs j r).1 ∈ (T j).sort (· ≤ ·) :=
          (Finset.mem_sort _).mpr (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩)
        rcases List.mem_iff_getElem.mp hmem with ⟨idx, hidx, heq⟩
        exact ⟨⟨idx, by rw [← hT_card j, ← Finset.length_sort (r := (· ≤ ·))]; exact hidx⟩, heq⟩
      let toFun : Fin (Ls' j).length → Fin (Ls' j).length := fun r => (hex_pos r).choose
      have htoFun_spec : ∀ r, sortFn (toFun r) = (fs j r).1 := fun r => (hex_pos r).choose_spec
      have htoFun_inj : Function.Injective toFun := by
        intro r₁ r₂ h
        have hval : (fs j r₁).1 = (fs j r₂).1 := by rw [← htoFun_spec r₁, ← htoFun_spec r₂, h]
        exact hinj j (Fin.ext hval)
      let σ_j : Equiv.Perm (Fin (Ls' j).length) :=
        Equiv.ofBijective toFun (Finite.injective_iff_bijective.mp htoFun_inj)
      refine ⟨σ_j, fun r => ?_⟩
      have hlt_s : (σ_j r).1 < ((T j).sort (· ≤ ·)).length := by
        rw [Finset.length_sort, hT_card j]; exact (σ_j r).2
      rw [list_getD_eq _ hlt_s]
      exact htoFun_spec r
    let σ : ∀ j : Fin s, Equiv.Perm (Fin (Ls' j).length) := fun j => (hbij_j j).choose
    have hσ_spec : ∀ j r, ((T j).sort (· ≤ ·)).getD (σ j r).1 0 = (fs j r).1 :=
      fun j => (hbij_j j).choose_spec
    refine ⟨⟨⟨e, E⟩, σ⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, GoodPair, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
      exact ⟨by simpa [e, hT_sum] using htot, fun j => (hT_card j).symm⟩
    · funext j r; exact Fin.ext (hσ_spec j r)
  · -- Summand equality (using `pfaffianList_permute_flatLists`!)
    intro q hq
    have hmem_pair := (Finset.mem_sigma.mp hq).1
    have hlen : ∀ j : Fin s, (Ls' j).length = (q.1.2 j).1.card :=
      (Finset.mem_filter.mp (Finset.mem_sigma.mp hmem_pair).2).2
    let v : ∀ j : Fin s, Fin (Ls' j).length → Fin s × ℕ := fun j idx =>
      (j, ((q.1.2 j).1.sort (· ≤ ·)).getD idx.1 0)
    dsimp only
    have hlist_fs : ∀ (hproof : ∀ j r, ((q.1.2 j).1.sort (· ≤ ·)).getD (q.2 j r).1 0 < N + 1),
        ((List.finRange s).flatMap fun j =>
          (List.ofFn fun r : Fin (Ls' j).length =>
            (⟨((q.1.2 j).1.sort (· ≤ ·)).getD (q.2 j r).1 0, hproof j r⟩ : Fin (N + 1))).map fun ℓ => (j, ℓ.1)) =
        (List.finRange s).flatMap fun j => List.ofFn (v j ∘ q.2 j) := by
      intro hproof
      apply List.flatMap_congr; intro j _
      rw [List.map_ofFn]; rfl
    have hlist_cv :
        ((List.finRange s).flatMap fun j => List.ofFn (v j)) = cauchyVerts q.1.2 := by
      unfold cauchyVerts
      apply List.flatMap_congr; intro j _
      apply List.ext_getElem
      · simp [hlen j]
      · intro idx hi1 hi2
        have hlt_s : idx < ((q.1.2 j).1.sort (· ≤ ·)).length := by
          rw [Finset.length_sort, ← hlen j]; simpa using hi1
        simp only [List.getElem_ofFn, List.getElem_map, v]
        rw [list_getD_eq _ hlt_s]
    rw [hlist_fs _, pfaffianList_permute_flatLists (cauchyPairEntry_skew p) v q.2, hlist_cv]

/-- Exact `[w^n]` coefficient of `pfaffianList (scaledPairSeries blk p α) (groupedVerts blk I)`. -/
private lemma scaledPairSeries_grouped_coeff {K : Type} [Field K] {k s : ℕ}
    (blk : Fin k → Fin s) (p : Fin s → K) (hp : Function.Injective p) (α : Fin k → K)
    {h : Fin k → ℕ} (I : ∀ i : Fin k, StrictPart (h i)) (n : ℕ) :
    PowerSeries.coeff n (pfaffianList (scaledPairSeries blk p α) (groupedVerts blk I)) =
      ∑ e : Fin s → Fin (2 * n + 1),
        if ∑ j : Fin s, (e j).1 = 2 * n then
          ∑ E : ∀ j : Fin s, StrictPart (e j).1,
            pfaffianList (cauchyPairEntry p) (cauchyVerts E) *
              ∏ j : Fin s, clusterFusionK blk α h j (e j).1 (fun i => I i.1) (E j)
        else 0 := by
  -- Step 1: Pass to `sqHom` (`w = t²`) so `[w^n] = [t^{2n}]`
  rw [← sqHom_coeff_two_mul, pfaffianList_map_ringHom (sqHom K)]
  let N := 2 * n
  set Ls : Fin s → List (Fin k × ℕ) := fun j => (clusterSites blk j).flatMap (siteVerts I)
  have hgrp_eq : groupedVerts blk I = (List.finRange s).flatMap Ls := rfl
  -- Step 2: Replace `sqHom ∘ scaledPairSeries` by `A'_t + A''_N` (agreeing on all `coeff r`, `r ≤ N`)
  let A'_t : (Fin k × ℕ) → (Fin k × ℕ) → PowerSeries K := fun u v =>
    if blk u.1 = blk v.1 then PowerSeries.C (cauchyPairEntry α u v) else 0
  let B_t : (Fin k × ℕ) → (Fin s × Fin (N + 1)) → PowerSeries K := fun u x =>
    if blk u.1 = x.1 then
      PowerSeries.C ((Nat.choose x.2.1 u.2 : K) * (α u.1) ^ (x.2.1 - u.2)) *
        PowerSeries.X ^ (2 * x.2.1 + 1)
    else 0
  let A''_N : (Fin k × ℕ) → (Fin k × ℕ) → PowerSeries K := fun u v =>
    ∑ x : Fin s × Fin (N + 1), ∑ y : Fin s × Fin (N + 1),
      B_t u x * B_t v y * PowerSeries.C (cauchyPairEntry p (x.1, x.2.1) (y.1, y.2.1))
  have hcongr_M : ∀ u v : Fin k × ℕ, ∀ r ≤ N,
      PowerSeries.coeff r (sqHom K (scaledPairSeries blk p α u v)) =
      PowerSeries.coeff r (A'_t u v + A''_N u v) := by
    intro u v r hr
    unfold scaledPairSeries
    by_cases hblk : blk u.1 = blk v.1
    · -- Intra-cluster: `A''_N u v = 0` because `cauchyPairEntry p (blk u.1, _) (blk u.1, _) = 0`
      have hA''0 : A''_N u v = 0 := by
        apply Finset.sum_eq_zero; intro x _
        apply Finset.sum_eq_zero; intro y _
        by_cases hx : blk u.1 = x.1
        · by_cases hy : blk v.1 = y.1
          · have hxy : x.1 = y.1 := hx.symm.trans (hblk.trans hy)
            simp [cauchyPairEntry, hxy]
          · simp [B_t, hy]
        · simp [B_t, hx]
      rw [hA''0, add_zero]
      simp only [A'_t, if_pos hblk, cauchyPairEntry]
      by_cases huv : u.1 = v.1
      · simp [huv]
      · rw [if_neg huv, if_neg huv, sqHom_C]
    · -- Inter-cluster: `A'_t u v = 0` and `A''_N u v` matches by `cauchyInterSeries_taylor_coeff`
      have huv : u.1 ≠ v.1 := fun h => hblk (congrArg blk h)
      rw [if_neg huv, if_neg hblk]
      have hA'0 : A'_t u v = 0 := by simp [A'_t, hblk]
      rw [hA'0, zero_add]
      have hA''_eq : A''_N u v =
          ∑ ℓ₁ : Fin (N + 1), ∑ ℓ₂ : Fin (N + 1),
            (PowerSeries.C ((Nat.choose ℓ₁.1 u.2 : K) * (α u.1) ^ (ℓ₁.1 - u.2)) *
              PowerSeries.X ^ (2 * ℓ₁.1 + 1)) *
            (PowerSeries.C ((Nat.choose ℓ₂.1 v.2 : K) * (α v.1) ^ (ℓ₂.1 - v.2)) *
              PowerSeries.X ^ (2 * ℓ₂.1 + 1)) *
            PowerSeries.C (cauchyKernel (p (blk u.1)) (p (blk v.1)) ℓ₁.1 ℓ₂.1) := by
        unfold A''_N
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single (blk u.1)]
        · apply Finset.sum_congr rfl; intro ℓ₁ _
          rw [Fintype.sum_prod_type]
          rw [Finset.sum_eq_single (blk v.1)]
          · apply Finset.sum_congr rfl; intro ℓ₂ _
            simp only [B_t, ↓reduceIte, cauchyPairEntry, if_neg hblk]
          · intro j₂ _ hj₂
            apply Finset.sum_eq_zero; intro ℓ₂ _
            simp [B_t, Ne.symm hj₂]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro j₁ _ hj₁
          apply Finset.sum_eq_zero; intro ℓ₁ _
          apply Finset.sum_eq_zero; intro y _
          simp [B_t, Ne.symm hj₁]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hA''_eq]
      exact cauchyInterSeries_taylor_coeff (fun heq => hblk (hp heq)) (α u.1) (α v.1) u.2 v.2 N r hr
  rw [pfaffianList_powerSeries_coeff_congr N (groupedVerts blk I) (fun u _ v _ => hcongr_M u v) N le_rfl]
  -- Step 3: Split `Pf(A'_t + A''_N)` via `pfaffianList_add` and `sum_subset_flatLists`
  rw [hgrp_eq]
  conv_lhs => arg 2; rw [← List.ofFn_get ((List.finRange s).flatMap Ls)]
  rw [pfaffianList_add A'_t A''_N]
  have hLs_blk : ∀ j : Fin s, ∀ u ∈ Ls j, blk u.1 = j := by
    intro j u hu
    simp only [Ls, List.mem_flatMap, clusterSites, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq, siteVerts, List.mem_map] at hu
    rcases hu with ⟨i, hi, g, _, rfl⟩
    exact hi
  have hblock_A' : ∀ (j₁ j₂ : Fin s), j₁ ≠ j₂ → ∀ x ∈ Ls j₁, ∀ y ∈ Ls j₂, A'_t x y = 0 := by
    intro j₁ j₂ hne x hx y hy
    simp only [A'_t, hLs_blk j₁ x hx, hLs_blk j₂ y hy, if_neg hne]
  rw [sum_subset_flatLists Ls A'_t hblock_A' (pfaffianList A''_N), map_sum]
  -- Step 4: For each `Ss`, evaluate `coeff (2 * n)` using `pfaffianList_map_ringHom PowerSeries.C` and `pullback_flatLists_coeff`
  have hSs_term : ∀ Ss : ∀ j : Fin s, Finset (Fin (Ls j).length),
      PowerSeries.coeff (2 * n)
        ((∏ j : Fin s, (-1 : PowerSeries K) ^ subsetInv (Ss j) *
            pfaffianList A'_t (sublistVec (Ls j).get (Ss j))) *
          pfaffianList A''_N ((List.finRange s).flatMap fun j => sublistVec (Ls j).get (Ss j)ᶜ)) =
      (∏ j : Fin s, (-1 : K) ^ subsetInv (Ss j) *
          pfaffianList (cauchyPairEntry α) (sublistVec (Ls j).get (Ss j))) *
        (∑ e : Fin s → Fin (2 * n + 1),
          if ∑ j : Fin s, (e j).1 = 2 * n then
            ∑ E : ∀ j : Fin s, StrictPart (e j).1,
              pfaffianList (cauchyPairEntry p) (cauchyVerts E) *
                ∏ j : Fin s, wedgeCoeff α (sublistVec (Ls j).get (Ss j)ᶜ) (E j)
          else 0) := by
    intro Ss
    have hprod_C :
        (∏ j : Fin s, (-1 : PowerSeries K) ^ subsetInv (Ss j) *
          pfaffianList A'_t (sublistVec (Ls j).get (Ss j))) =
        PowerSeries.C (∏ j : Fin s, (-1 : K) ^ subsetInv (Ss j) *
          pfaffianList (cauchyPairEntry α) (sublistVec (Ls j).get (Ss j))) := by
      rw [map_prod]
      apply Finset.prod_congr rfl; intro j _
      rw [map_mul, map_pow, map_neg, map_one, pfaffianList_map_ringHom (PowerSeries.C : K →+* PowerSeries K)]
      congr 1
      apply pfaffianList_congr
      intro x hx y hy
      rcases sublistVec_mem hx with ⟨ix, _, rfl⟩
      rcases sublistVec_mem hy with ⟨iy, _, rfl⟩
      have hbx : blk ((Ls j).get ix).1 = j := hLs_blk j _ (List.get_mem _ ix)
      have hby : blk ((Ls j).get iy).1 = j := hLs_blk j _ (List.get_mem _ iy)
      have heq : blk ((Ls j).get ix).1 = blk ((Ls j).get iy).1 := hbx.trans hby.symm
      simp only [A'_t, if_pos heq]
    rw [hprod_C, PowerSeries.coeff_C_mul]
    congr 1
    have hsub_blk : ∀ j : Fin s, ∀ u ∈ sublistVec (Ls j).get (Ss j)ᶜ, blk u.1 = j := by
      intro j u hu
      rcases sublistVec_mem hu with ⟨i, _, rfl⟩
      exact hLs_blk j _ (List.get_mem _ i)
    exact pullback_flatLists_coeff blk p α n (fun j => sublistVec (Ls j).get (Ss j)ᶜ) hsub_blk
  rw [Finset.sum_congr rfl fun Ss _ => hSs_term Ss]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro e _
  by_cases hsum : ∑ j : Fin s, (e j).1 = 2 * n
  · simp only [if_pos hsum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro E _
    have hfact :
        (∑ Ss : ∀ j : Fin s, Finset (Fin (Ls j).length),
          (∏ j : Fin s, (-1 : K) ^ subsetInv (Ss j) *
              pfaffianList (cauchyPairEntry α) (sublistVec (Ls j).get (Ss j))) *
            (pfaffianList (cauchyPairEntry p) (cauchyVerts E) *
              ∏ j : Fin s, wedgeCoeff α (sublistVec (Ls j).get (Ss j)ᶜ) (E j))) =
        pfaffianList (cauchyPairEntry p) (cauchyVerts E) *
          ∑ Ss : ∀ j : Fin s, Finset (Fin (Ls j).length),
            ∏ j : Fin s,
              (-1 : K) ^ subsetInv (Ss j) *
                pfaffianList (cauchyPairEntry α) (sublistVec (Ls j).get (Ss j)) *
                wedgeCoeff α (sublistVec (Ls j).get (Ss j)ᶜ) (E j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro Ss _
      rw [mul_left_comm, ← Finset.prod_mul_distrib]
    rw [hfact]
    congr 1
    rw [← Fintype.prod_sum (f := fun j S_j =>
      (-1 : K) ^ subsetInv S_j *
        pfaffianList (cauchyPairEntry α) (sublistVec (Ls j).get S_j) *
        wedgeCoeff α (sublistVec (Ls j).get S_jᶜ) (E j))]
    apply Finset.prod_congr rfl; intro j _
    unfold clusterFusionK clusterFusion
    rw [clusterVertsSub_eq blk I j]
  · simp only [if_neg hsum, mul_zero, Finset.sum_const_zero]

/-- Complete Part (1) of Lemma 5.1 (Cluster fusion over every field `K`). -/
private theorem cluster_fusion_part1 (K : Type) [Field K] {k s : ℕ} (blk : Fin k → Fin s)
    (α : Fin k → K) (hα : ∀ i i' : Fin k, blk i = blk i' → i ≠ i' → α i ≠ α i')
    (h : Fin k → ℕ) :
    ∃ (ε_perm : ℤ)
      (I_fusion : ∀ (j : Fin s) (e : ℕ),
        ((i : { i : Fin k // blk i = j }) → StrictPart (h i.1)) → StrictPart e → K),
      (ε_perm = 1 ∨ ε_perm = -1) ∧
      (Monotone blk → ε_perm = 1) ∧
      (∀ (j : Fin s) (i₀ : Fin k) (h_sing : ∀ i : Fin k, blk i = j ↔ i = i₀)
          (_hα₀ : α i₀ = 0) (e : ℕ)
          (I_j : (i : { i : Fin k // blk i = j }) → StrictPart (h i.1))
          (E : StrictPart e),
        I_fusion j e I_j E =
          if E.1 = (I_j ⟨i₀, (h_sing i₀).mpr rfl⟩).1 then 1 else 0) ∧
      (∀ (j : Fin s) (i₀ i₁ : Fin k) (_hlt : i₀ < i₁)
          (h_pair : ∀ i : Fin k, blk i = j ↔ i = i₀ ∨ i = i₁)
          (_hα₀ : α i₀ = 0) (_hα₁ : α i₁ = 1) (e : ℕ)
          (I_j : (i : { i : Fin k // blk i = j }) → StrictPart (h i.1))
          (E : StrictPart e),
        I_fusion j e I_j E =
          (twoPtFusionDef e (h i₁) (h i₀)
            (I_j ⟨i₀, (h_pair i₀).mpr (Or.inl rfl)⟩)
            (I_j ⟨i₁, (h_pair i₁).mpr (Or.inr rfl)⟩) E : K)) ∧
      (∀ (p : Fin s → K) (_hp : Function.Injective p),
        let Q : Polynomial K :=
          ∏ x ∈ Finset.univ.filter (fun x : Fin k × Fin k => x.1 < x.2 ∧ blk x.1 ≠ blk x.2),
            (Polynomial.C (p (blk x.1) - p (blk x.2)) +
              Polynomial.C (α x.1 - α x.2) * Polynomial.X) ^ ((∑ i : Fin k, h i) / 2)
        Q.eval 0 ≠ 0 ∧
        (∀ w : K, Function.Injective (fun i : Fin k => p (blk i) + w * α i) →
          Q.eval w ≠ 0) ∧
        ∃ P : (∀ i : Fin k, StrictPart (h i)) → Polynomial K,
          ∀ I : ∀ i : Fin k, StrictPart (h i),
            (algebraMap (Polynomial K) (RatFunc K) (P I) =
              algebraMap (Polynomial K) (RatFunc K) Q *
                (RatFunc.X ^ ((∑ i : Fin k, h i) / 2)) *
                pfaffianList
                  (cauchyPairEntry (fun i : Fin k =>
                    RatFunc.C (p (blk i)) + RatFunc.X * RatFunc.C (α i)))
                  (cauchyVerts I)) ∧
            (∀ w : K, Function.Injective (fun i : Fin k => p (blk i) + w * α i) →
              (P I).eval w =
                Q.eval w * w ^ ((∑ i : Fin k, h i) / 2) *
                  pfaffianList
                    (cauchyPairEntry (fun i : Fin k => p (blk i) + w * α i))
                    (cauchyVerts I)) ∧
            ((P I : PowerSeries K) =
              (Q : PowerSeries K) *
                PowerSeries.mk (fun n : ℕ =>
                  (ε_perm : K) *
                    ∑ e : Fin s → Fin (2 * n + 1),
                      if ∑ j : Fin s, (e j).1 = 2 * n then
                        ∑ E : ∀ j : Fin s, StrictPart (e j).1,
                          pfaffianList (cauchyPairEntry p) (cauchyVerts E) *
                            ∏ j : Fin s, I_fusion j (e j).1 (fun i => I i.1) (E j)
                      else 0))) := by
  refine ⟨epsPerm blk h, clusterFusionK blk α h,
    epsPerm_pm_one blk h, epsPerm_monotone blk h,
    clusterFusionK_singleton blk α h,
    clusterFusionK_twoPt blk α h, ?_⟩
  intro p hp
  refine ⟨Qdeg_eval_zero_ne_zero blk p hp α ((∑ i : Fin k, h i) / 2),
    fun w hinj => Qdeg_eval_ne_zero blk p α ((∑ i : Fin k, h i) / 2) w hinj,
    fun I => clearedPfaffian blk p α (cauchyVerts I), ?_⟩
  intro I
  have henergy : listEnergy (cauchyVerts I) = ∑ i : Fin k, h i := listEnergy_cauchyVerts I
  refine ⟨?_, ?_, ?_⟩
  · simpa [henergy, Qdeg, interPairs, linPoly] using
      clearedPfaffian_ratFunc blk p hp α hα (cauchyVerts I)
  · intro w hinj
    simpa [henergy, Qdeg, interPairs, linPoly] using
      clearedPfaffian_eval blk p hp α w hinj (cauchyVerts I)
  · have hps := clearedPfaffian_toPowerSeries blk p hp α (cauchyVerts I)
    rw [henergy] at hps
    rw [hps]
    congr 1
    ext n
    rw [pfaffianList_cauchyVerts_eq_grouped blk (scaledPairSeries_skew blk p α) I,
      PowerSeries.coeff_mk]
    have hconst : (epsPerm blk h : PowerSeries K) = PowerSeries.C (epsPerm blk h : K) := by
      simp
    rw [hconst, PowerSeries.coeff_C_mul, scaledPairSeries_grouped_coeff blk p hp α I n]

/-! ## Section 4: Two-point surjectivity over `ℤ` (Lemma 5.1(2)) -/

/-! ### Section 4a: Pure-`ℤ` test forms and exact binomial pairing -/

private def testForm (c d u : ℕ) : ℤ :=
  if c ≤ u ∧ u ≤ c + d then (-1 : ℤ) ^ (u - c) * (Nat.choose d (u - c) : ℤ) else 0

private lemma testForm_eq_zero_of_lt {c d u : ℕ} (h : u < c) : testForm c d u = 0 := by
  unfold testForm; rw [if_neg (by omega)]

private lemma testForm_eq_zero_of_gt {c d u : ℕ} (h : c + d < u) : testForm c d u = 0 := by
  unfold testForm; rw [if_neg (by omega)]

private lemma testForm_self (c d : ℕ) : testForm c d c = 1 := by
  unfold testForm; simp

private lemma alt_choose_succ_sum (d : ℕ) (f : ℕ → ℤ) :
    ∑ j ∈ Finset.range (d + 2), (-1 : ℤ) ^ j * (Nat.choose (d + 1) j : ℤ) * f j =
      (∑ j ∈ Finset.range (d + 1), (-1 : ℤ) ^ j * (Nat.choose d j : ℤ) * f j) -
      (∑ j ∈ Finset.range (d + 1), (-1 : ℤ) ^ j * (Nat.choose d j : ℤ) * f (j + 1)) := by
  rw [Finset.sum_range_succ']
  have hterm : ∀ j ∈ Finset.range (d + 1),
      (-1 : ℤ) ^ (j + 1) * (Nat.choose (d + 1) (j + 1) : ℤ) * f (j + 1) =
      (-1 : ℤ) ^ (j + 1) * (Nat.choose d (j + 1) : ℤ) * f (j + 1) +
      (- ((-1 : ℤ) ^ j * (Nat.choose d j : ℤ) * f (j + 1))) := by
    intro j _
    rw [Nat.choose_succ_succ]
    push_cast
    rw [pow_succ]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have hfirst :
      (∑ j ∈ Finset.range (d + 1), (-1 : ℤ) ^ (j + 1) * (Nat.choose d (j + 1) : ℤ) * f (j + 1)) +
        (-1 : ℤ) ^ 0 * (Nat.choose (d + 1) 0 : ℤ) * f 0 =
      ∑ j ∈ Finset.range (d + 1), (-1 : ℤ) ^ j * (Nat.choose d j : ℤ) * f j := by
    rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self d)]
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, pow_zero, Nat.choose_zero_right,
      Nat.cast_one, one_mul]
    rw [Finset.sum_range_succ']
    simp
  linarith only [hfirst]

private lemma altBinomSum (d c b' : ℕ) :
    ∑ j ∈ Finset.range (d + 1),
      (-1 : ℤ) ^ j * (Nat.choose d j : ℤ) * (Nat.choose (c + b' + j) b' : ℤ) =
    if b' < d then 0 else (-1 : ℤ) ^ d * (Nat.choose (c + b') (b' - d) : ℤ) := by
  induction d generalizing c with
  | zero => simp
  | succ d ih =>
    rw [alt_choose_succ_sum]
    have hshift :
        (∑ j ∈ Finset.range (d + 1),
          (-1 : ℤ) ^ j * (Nat.choose d j : ℤ) * (Nat.choose (c + b' + (j + 1)) b' : ℤ)) =
        ∑ j ∈ Finset.range (d + 1),
          (-1 : ℤ) ^ j * (Nat.choose d j : ℤ) * (Nat.choose ((c + 1) + b' + j) b' : ℤ) := by
      apply Finset.sum_congr rfl; intro j _
      rw [show c + b' + (j + 1) = (c + 1) + b' + j by omega]
    rw [hshift, ih c, ih (c + 1)]
    by_cases hlt : b' < d
    · rw [if_pos hlt, if_pos hlt, if_pos (by omega), sub_zero]
    · by_cases heq : b' = d
      · subst heq
        rw [if_neg hlt, if_neg hlt, if_pos (Nat.lt_succ_self b')]
        simp
      · have hge : d + 1 ≤ b' := by omega
        rw [if_neg hlt, if_neg hlt, if_neg (by omega)]
        set k := b' - (d + 1)
        have hk1 : b' - d = k + 1 := by omega
        have hc1 : c + 1 + b' = (c + b') + 1 := by omega
        rw [hk1, hc1, Nat.choose_succ_succ (c + b') k]
        push_cast
        rw [pow_succ]
        ring

private lemma testForm_pairing (c d b' M_u : ℕ) (hM : c + d < M_u) :
    ∑ u : Fin M_u, testForm c d u.1 * twoPtKernelZ u.1 b' =
      if b' < d then 0 else (-1 : ℤ) ^ (b' + d + 1) * (Nat.choose (c + b') (b' - d) : ℤ) := by
  set S : Finset (Fin M_u) := Finset.univ.filter fun u : Fin M_u => c ≤ u.1 ∧ u.1 ≤ c + d
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · have hbij :
        (∑ u ∈ S, testForm c d u.1 * twoPtKernelZ u.1 b') =
        ∑ j ∈ Finset.range (d + 1),
          (-1 : ℤ) ^ j * (Nat.choose d j : ℤ) * twoPtKernelZ (c + j) b' := by
      symm
      refine Finset.sum_bij (fun j hj => (⟨c + j, by have := Finset.mem_range.mp hj; omega⟩ : Fin M_u))
        ?_ ?_ ?_ ?_
      · intro j hj
        have hj' := Finset.mem_range.mp hj
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · intro j₁ _ j₂ _ h
        have := congrArg Fin.val h; dsimp at this; omega
      · intro u hu
        have hbounds := (Finset.mem_filter.mp hu).2
        refine ⟨u.1 - c, Finset.mem_range.mpr (by omega), Fin.ext (by dsimp; omega)⟩
      · intro j hj
        have hj' := Finset.mem_range.mp hj
        simp only [testForm, le_add_iff_nonneg_right, zero_le, true_and,
          if_pos (show c + j ≤ c + d by omega), Nat.add_sub_cancel_left]
    rw [hbij]
    have hfactor :
        (∑ j ∈ Finset.range (d + 1),
          (-1 : ℤ) ^ j * (Nat.choose d j : ℤ) * twoPtKernelZ (c + j) b') =
        (-1 : ℤ) ^ (b' + 1) *
          ∑ j ∈ Finset.range (d + 1),
            (-1 : ℤ) ^ j * (Nat.choose d j : ℤ) * (Nat.choose (c + b' + j) b' : ℤ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      unfold twoPtKernelZ
      have hch : Nat.choose (c + j + b') (c + j) = Nat.choose (c + b' + j) b' := by
        rw [Nat.choose_symm_add, show c + j + b' = c + b' + j by omega]
      rw [hch]; ring
    rw [hfactor, altBinomSum]
    split_ifs
    · rw [mul_zero]
    · rw [show b' + d + 1 = (b' + 1) + d by omega, pow_add]; ring
  · intro u _ hu
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    unfold testForm
    rw [if_neg hu, zero_mul]

private lemma testForm_pairing_eq_zero_of_lt {c d b' M_u : ℕ} (hM : c + d < M_u) (hlt : b' < d) :
    ∑ u : Fin M_u, testForm c d u.1 * twoPtKernelZ u.1 b' = 0 := by
  rw [testForm_pairing c d b' M_u hM, if_pos hlt]

private lemma testForm_pairing_self {c d M_u : ℕ} (hM : c + d < M_u) :
    ∑ u : Fin M_u, testForm c d u.1 * twoPtKernelZ u.1 d = -1 := by
  rw [testForm_pairing c d d M_u hM, if_neg (lt_irrefl d), Nat.sub_self, Nat.choose_zero_right]
  rw [show d + d + 1 = 2 * d + 1 by omega, pow_succ, pow_mul]
  norm_num

/-! ### Section 4b: Alternating property and bilinear expansion of `twoPtFusionDef` -/

private lemma twoPtIntraZ_diag (x : Fin 2 × ℕ) : twoPtIntraZ x x = 0 := by
  simp [twoPtIntraZ]

private lemma twoPtIntraZ_skew (x y : Fin 2 × ℕ) : twoPtIntraZ y x = - twoPtIntraZ x y := by
  rcases x with ⟨x1, x2⟩
  rcases y with ⟨y1, y2⟩
  fin_cases x1 <;> fin_cases y1 <;> simp [twoPtIntraZ]

private lemma subsetInv_swap_adj {n : ℕ} (S : Finset (Fin n)) (p : ℕ) (hp : p + 1 < n) :
    let i₀ : Fin n := ⟨p, by omega⟩
    let i₁ : Fin n := ⟨p + 1, hp⟩
    let τ := Equiv.swap i₀ i₁
    ((i₀ ∈ S ↔ i₁ ∈ S) → S.map τ.toEmbedding = S) ∧
    (i₀ ∈ S → i₁ ∉ S → subsetInv (S.map τ.toEmbedding) = subsetInv S + 1) := by
  dsimp only
  set i₀ : Fin n := ⟨p, by omega⟩
  set i₁ : Fin n := ⟨p + 1, hp⟩
  set τ := Equiv.swap i₀ i₁
  constructor
  · intro hiff
    ext x
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨a, ha, rfl⟩
      by_cases h0 : a = i₀
      · subst h0; rw [Equiv.swap_apply_left]; exact hiff.mp ha
      · by_cases h1 : a = i₁
        · subst h1; rw [Equiv.swap_apply_right]; exact hiff.mpr ha
        · rw [Equiv.swap_apply_of_ne_of_ne h0 h1]; exact ha
    · intro hx
      refine ⟨τ x, ?_, by simp [τ]⟩
      by_cases h0 : x = i₀
      · subst h0; rw [Equiv.swap_apply_left]; exact hiff.mp hx
      · by_cases h1 : x = i₁
        · subst h1; rw [Equiv.swap_apply_right]; exact hiff.mpr hx
        · rw [Equiv.swap_apply_of_ne_of_ne h0 h1]; exact hx
  · intro hi₀ hi₁
    unfold subsetInv
    rw [Finset.sum_map]
    rw [← Finset.add_sum_erase S _ hi₀, ← Finset.add_sum_erase S _ hi₀]
    have hmem_compl : ∀ x : Fin n, x ∈ (S.map τ.toEmbedding)ᶜ ↔ τ x ∈ Sᶜ := by
      intro x
      simp only [Finset.mem_compl, Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · intro h hx; exact h ⟨τ x, hx, by simp [τ]⟩
      · rintro h ⟨a, ha, rfl⟩; exact h (by simpa [τ] using ha)
    have hrest :
        (∑ a ∈ S.erase i₀, ((S.map τ.toEmbedding)ᶜ.filter (· < τ a)).card) =
        ∑ a ∈ S.erase i₀, (Sᶜ.filter (· < a)).card := by
      apply Finset.sum_congr rfl
      intro a ha
      have ha0 : a ≠ i₀ := (Finset.mem_erase.mp ha).1
      have haS : a ∈ S := (Finset.mem_erase.mp ha).2
      have ha1 : a ≠ i₁ := fun h => hi₁ (h ▸ haS)
      have hτa : τ a = a := Equiv.swap_apply_of_ne_of_ne ha0 ha1
      rw [hτa]
      have hfilt : (S.map τ.toEmbedding)ᶜ.filter (· < a) = (Sᶜ.filter (· < a)).map τ.toEmbedding := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨hx, hlt⟩
          refine ⟨τ x, ⟨(hmem_compl x).mp hx, ?_⟩, by simp [τ]⟩
          by_cases hx0 : x = i₀
          · subst hx0; rw [Equiv.swap_apply_left]
            exact Fin.mk_lt_mk.mpr (by
              have h1 : p < a.1 := hlt
              have h2 : a.1 ≠ p + 1 := fun h => ha1 (Fin.ext h)
              omega)
          · by_cases hx1 : x = i₁
            · subst hx1; rw [Equiv.swap_apply_right]
              exact Fin.mk_lt_mk.mpr (by have : p + 1 < a.1 := hlt; omega)
            · rw [Equiv.swap_apply_of_ne_of_ne hx0 hx1]; exact hlt
        · rintro ⟨b, ⟨hb, hlt⟩, rfl⟩
          refine ⟨(hmem_compl (τ b)).mpr (by simpa [τ] using hb), ?_⟩
          by_cases hb0 : b = i₀
          · subst hb0; rw [Equiv.swap_apply_left]
            exact Fin.mk_lt_mk.mpr (by
              have h1 : p < a.1 := hlt
              have h2 : a.1 ≠ p + 1 := fun h => ha1 (Fin.ext h)
              omega)
          · by_cases hb1 : b = i₁
            · subst hb1; rw [Equiv.swap_apply_right]
              exact Fin.mk_lt_mk.mpr (by have : p + 1 < a.1 := hlt; omega)
            · rw [Equiv.swap_apply_of_ne_of_ne hb0 hb1]; exact hlt
      rw [hfilt, Finset.card_map]
    have hhead :
        ((S.map τ.toEmbedding)ᶜ.filter (· < τ i₀)).card = (Sᶜ.filter (· < i₀)).card + 1 := by
      have hτ0 : τ i₀ = i₁ := Equiv.swap_apply_left i₀ i₁
      rw [hτ0]
      have hfilt : (S.map τ.toEmbedding)ᶜ.filter (· < i₁) = insert i₀ (Sᶜ.filter (· < i₀)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hx, hlt⟩
          by_cases hx0 : x = i₀
          · exact Or.inl hx0
          · right
            have hlt0 : x < i₀ := Fin.mk_lt_mk.mpr (by
              have h1 : x.1 < p + 1 := hlt
              have h2 : x.1 ≠ p := fun h => hx0 (Fin.ext h)
              omega)
            have hx1 : x ≠ i₁ := ne_of_lt hlt
            refine ⟨?_, hlt0⟩
            have := (hmem_compl x).mp hx
            rwa [Equiv.swap_apply_of_ne_of_ne hx0 hx1] at this
        · rintro (rfl | ⟨hx, hlt0⟩)
          · refine ⟨(hmem_compl i₀).mpr ?_, Fin.mk_lt_mk.mpr (by omega)⟩
            rw [Equiv.swap_apply_left]; exact Finset.mem_compl.mpr hi₁
          · have hx0 : x ≠ i₀ := ne_of_lt hlt0
            have hlt1 : x < i₁ := Fin.mk_lt_mk.mpr (by have : x.1 < p := hlt0; omega)
            have hx1 : x ≠ i₁ := ne_of_lt hlt1
            refine ⟨(hmem_compl x).mpr ?_, hlt1⟩
            rw [Equiv.swap_apply_of_ne_of_ne hx0 hx1]; exact hx
      have hnotmem : i₀ ∉ Sᶜ.filter (· < i₀) := by simp
      rw [hfilt, Finset.card_insert_of_notMem hnotmem]
    simp only [Equiv.coe_toEmbedding]
    rw [hrest, hhead]; omega

private lemma wedgeCoeff_swap_adj {R : Type} [CommRing R] {k : ℕ} (α : Fin k → R)
    (L₁ L₂ : List (Fin k × ℕ)) (a b : Fin k × ℕ) {e : ℕ} (E : StrictPart e) :
    wedgeCoeff α (L₁ ++ b :: a :: L₂) E = - wedgeCoeff α (L₁ ++ a :: b :: L₂) E := by
  unfold wedgeCoeff
  set L := L₁ ++ a :: b :: L₂
  set L' := L₁ ++ b :: a :: L₂
  have hlen_eq : L'.length = L.length := by simp [L, L']
  by_cases hlen : L.length = E.1.card
  · rw [dif_pos (hlen_eq.trans hlen), dif_pos hlen]
    let p₀ : Fin E.1.card := ⟨L₁.length, by rw [← hlen]; simp [L]⟩
    let p₁ : Fin E.1.card := ⟨L₁.length + 1, by rw [← hlen]; simp [L]⟩
    have hne : p₀ ≠ p₁ := fun h => by have := congrArg Fin.val h; simp [p₀, p₁] at this
    let M : Matrix (Fin E.1.card) (Fin E.1.card) R := Matrix.of fun r c =>
      let g := (E.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort]; exact c.2)
      let u := L[r.1]'(by rw [hlen]; exact r.2)
      (Nat.choose g u.2 : R) * (α u.1) ^ (g - u.2)
    have hsub : (Matrix.of fun r c : Fin E.1.card =>
        let g := (E.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort]; exact c.2)
        let u := L'[r.1]'(by rw [hlen_eq, hlen]; exact r.2)
        (Nat.choose g u.2 : R) * (α u.1) ^ (g - u.2)) =
      M.submatrix (Equiv.swap p₀ p₁) id := by
      ext r c
      simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq, M]
      have hget : L'[r.1]'(by rw [hlen_eq, hlen]; exact r.2) =
          L[(Equiv.swap p₀ p₁ r).1]'(by rw [hlen]; exact (Equiv.swap p₀ p₁ r).2) := by
        by_cases h0 : r = p₀
        · subst h0
          rw [Equiv.swap_apply_left]
          simp [L, L', p₀, p₁]
        · by_cases h1 : r = p₁
          · subst h1
            rw [Equiv.swap_apply_right]
            simp [L, L', p₀, p₁]
          · rw [Equiv.swap_apply_of_ne_of_ne h0 h1]
            have hr0 : r.1 ≠ L₁.length := fun h => h0 (Fin.ext h)
            have hr1 : r.1 ≠ L₁.length + 1 := fun h => h1 (Fin.ext h)
            by_cases hlt : r.1 < L₁.length
            · simp [L, L', List.getElem_append_left hlt]
            · have hge : L₁.length + 2 ≤ r.1 := by omega
              simp only [L, L', List.getElem_append_right (show L₁.length ≤ r.1 by omega)]
              have hcons2 : ∀ (x y : Fin k × ℕ) (L₀ : List (Fin k × ℕ)) (d : ℕ) (hd : 2 ≤ d)
                  (hlt' : d < (x :: y :: L₀).length), (x :: y :: L₀)[d]'hlt' = L₀[d - 2]'(by simp at hlt'; omega) := by
                intro x y L₀ d hd hlt'
                rcases d with _ | _ | d'
                · omega
                · omega
                · rfl
              rw [hcons2 b a L₂ (r.1 - L₁.length) (by omega), hcons2 a b L₂ (r.1 - L₁.length) (by omega)]
      rw [hget]
    rw [hsub, Matrix.det_permute, Equiv.Perm.sign_swap hne]
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul, M]
  · rw [dif_neg (by omega), dif_neg hlen, neg_zero]

private lemma clusterFusion_swap_adj {k : ℕ} {A_intra : (Fin k × ℕ) → (Fin k × ℕ) → ℤ}
    (hskew : ∀ x y, A_intra y x = - A_intra x y) (α : Fin k → ℤ)
    (L₁ L₂ : List (Fin k × ℕ)) (a b : Fin k × ℕ) {e : ℕ} (E : StrictPart e) :
    clusterFusion A_intra α (L₁ ++ b :: a :: L₂) E =
      - clusterFusion A_intra α (L₁ ++ a :: b :: L₂) E := by
  unfold clusterFusion
  set L := L₁ ++ a :: b :: L₂
  set L' := L₁ ++ b :: a :: L₂
  have hlen : L.length = L'.length := by simp [L, L']
  have hp : L₁.length + 1 < L.length := by simp [L]
  let i₀ : Fin L.length := ⟨L₁.length, by omega⟩
  let i₁ : Fin L.length := ⟨L₁.length + 1, hp⟩
  let τ : Equiv.Perm (Fin L.length) := Equiv.swap i₀ i₁
  let eqv : Fin L.length ≃ Fin L'.length := (Fin.castOrderIso hlen).toEquiv
  let φ : Fin L.length ≃ Fin L'.length := τ.trans eqv
  rw [← Finset.sum_neg_distrib]
  symm
  refine Finset.sum_bij (fun S _ => S.map φ.toEmbedding)
    (fun _ _ => Finset.mem_univ _)
    (fun S₁ _ S₂ _ h => Finset.map_injective _ h)
    (fun T _ => ⟨T.map φ.symm.toEmbedding, Finset.mem_univ _, by ext x; simp⟩)
    ?_
  intro S _
  -- Helper: `subsetInv` is invariant under `eqv`
  have hinv_eqv : ∀ T : Finset (Fin L.length), subsetInv (T.map eqv.toEmbedding) = subsetInv T := by
    intro T
    unfold subsetInv
    rw [Finset.sum_map]
    apply Finset.sum_congr rfl; intro x _
    have hfilt : (T.map eqv.toEmbedding)ᶜ.filter (· < eqv x) = (Tᶜ.filter (· < x)).map eqv.toEmbedding := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨hy, hlt⟩
        have hlt_val : y.1 < (eqv x).1 := hlt
        refine ⟨eqv.symm y, ⟨fun hm => hy ⟨eqv.symm y, hm, by simp⟩,
          Fin.mk_lt_mk.mpr (by simpa [eqv] using hlt_val)⟩, by simp⟩
      · rintro ⟨z, ⟨hz, hlt⟩, rfl⟩
        exact ⟨fun ⟨w, hw, heq⟩ => hz (eqv.injective heq ▸ hw), Fin.mk_lt_mk.mpr (by simpa [eqv] using hlt)⟩
    simp only [Equiv.coe_toEmbedding]
    rw [hfilt, Finset.card_map]
  -- Helper: split `sublistVec` around `(i₀, i₁)`
  have hfin_split : List.finRange L.length =
      (List.finRange L.length).take L₁.length ++
        i₀ :: i₁ :: (List.finRange L.length).drop (L₁.length + 2) := by
    conv_lhs => rw [← List.take_append_drop L₁.length (List.finRange L.length)]
    rw [List.drop_eq_getElem_cons (by simp [L])]
    rw [List.drop_eq_getElem_cons (by simp [L])]
    simp [i₀, i₁]
  have hfin_split' : List.finRange L'.length = (List.finRange L.length).map eqv := by
    apply List.ext_getElem
    · simp [hlen]
    · intro k hk1 hk2; apply Fin.ext; simp [eqv]
  have hmap_comp : ∀ T : Finset (Fin L.length),
      T.map φ.toEmbedding = (T.map τ.toEmbedding).map eqv.toEmbedding := by
    intro T; rw [Finset.map_map]; rfl
  have hcompl_eq : (S.map φ.toEmbedding)ᶜ = (Sᶜ.map τ.toEmbedding).map eqv.toEmbedding := by
    ext x
    simp only [Finset.mem_compl, Finset.mem_map, Equiv.coe_toEmbedding, φ]
    constructor
    · intro hx
      refine ⟨eqv.symm x, ⟨τ (eqv.symm x), fun h => hx ⟨τ (eqv.symm x), h, by simp [τ]⟩, by simp [τ]⟩,
        by simp⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩ ⟨z, hz, heq⟩
      have hzy : z = y := by
        have h1 : τ z = τ y := eqv.injective heq
        exact τ.injective h1
      exact hy (hzy ▸ hz)
  have hsplit_sub : ∀ T : Finset (Fin L.length),
      let Pre := (((List.finRange L.length).take L₁.length).filter (fun i => decide (i ∈ T))).map L.get
      let Post := (((List.finRange L.length).drop (L₁.length + 2)).filter (fun i => decide (i ∈ T))).map L.get
      sublistVec L.get T = Pre ++ (if i₀ ∈ T then [a] else []) ++ (if i₁ ∈ T then [b] else []) ++ Post ∧
      sublistVec L'.get ((T.map τ.toEmbedding).map eqv.toEmbedding) =
        Pre ++ (if i₁ ∈ T then [b] else []) ++ (if i₀ ∈ T then [a] else []) ++ Post := by
    intro T
    dsimp only
    have hL_i0 : L.get i₀ = a := by simp [L, i₀, List.get_eq_getElem]
    have hL_i1 : L.get i₁ = b := by simp [L, i₁, List.get_eq_getElem]
    have hL'_i0 : L'.get (eqv i₀) = b := by simp [L', i₀, eqv, List.get_eq_getElem]
    have hL'_i1 : L'.get (eqv i₁) = a := by simp [L', i₁, eqv, List.get_eq_getElem]
    have h1 : sublistVec L.get T =
        (((List.finRange L.length).take L₁.length).filter (fun i => decide (i ∈ T))).map L.get ++
        (if i₀ ∈ T then [a] else []) ++ (if i₁ ∈ T then [b] else []) ++
        (((List.finRange L.length).drop (L₁.length + 2)).filter (fun i => decide (i ∈ T))).map L.get := by
      unfold sublistVec
      conv_lhs => rw [hfin_split]
      simp only [List.filter_append, List.filter_cons, List.map_append, List.append_assoc]
      by_cases h0 : i₀ ∈ T <;> by_cases h1 : i₁ ∈ T <;>
        simp only [h0, h1, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true,
          List.map_cons, hL_i0, hL_i1, List.nil_append, List.cons_append]
    have h2 : sublistVec L'.get ((T.map τ.toEmbedding).map eqv.toEmbedding) =
        (((List.finRange L.length).take L₁.length).filter (fun i => decide (i ∈ T))).map L.get ++
        (if i₁ ∈ T then [b] else []) ++ (if i₀ ∈ T then [a] else []) ++
        (((List.finRange L.length).drop (L₁.length + 2)).filter (fun i => decide (i ∈ T))).map L.get := by
      unfold sublistVec
      rw [hfin_split', List.filter_map, List.map_map]
      have hpred : ((fun x : Fin L'.length => decide (x ∈ (T.map τ.toEmbedding).map eqv.toEmbedding)) ∘ eqv) =
          (fun i : Fin L.length => decide (i ∈ T.map τ.toEmbedding)) := by
        funext i; simp
      rw [hpred]
      conv_lhs => rw [hfin_split]
      simp only [List.filter_append, List.filter_cons, List.map_append, List.append_assoc]
      have hmem0 : i₀ ∈ T.map τ.toEmbedding ↔ i₁ ∈ T := by
        simp only [Finset.mem_map, Equiv.coe_toEmbedding]
        exact ⟨fun ⟨x, hx, h⟩ => by
            have hxi : x = i₁ := τ.injective (h.trans (Equiv.swap_apply_right i₀ i₁).symm)
            exact hxi ▸ hx,
          fun h => ⟨i₁, h, Equiv.swap_apply_right i₀ i₁⟩⟩
      have hmem1 : i₁ ∈ T.map τ.toEmbedding ↔ i₀ ∈ T := by
        simp only [Finset.mem_map, Equiv.coe_toEmbedding]
        exact ⟨fun ⟨x, hx, h⟩ => by
            have hxi : x = i₀ := τ.injective (h.trans (Equiv.swap_apply_left i₀ i₁).symm)
            exact hxi ▸ hx,
          fun h => ⟨i₀, h, Equiv.swap_apply_left i₀ i₁⟩⟩
      have hpre_eq :
          (((List.finRange L.length).take L₁.length).filter (fun i => decide (i ∈ T.map τ.toEmbedding))).map (L'.get ∘ eqv) =
          (((List.finRange L.length).take L₁.length).filter (fun i => decide (i ∈ T))).map L.get := by
        have hlt_take : ∀ i ∈ (List.finRange L.length).take L₁.length, i.1 < L₁.length := by
          intro i hi
          rcases List.mem_iff_getElem.mp hi with ⟨idx, hidx, rfl⟩
          have hlt : idx < L₁.length := (by simpa [List.length_take] using hidx : idx < L₁.length ∧ idx < L.length).1
          simp [hlt]
        have hf_eq : ((List.finRange L.length).take L₁.length).filter (fun i => decide (i ∈ T.map τ.toEmbedding)) =
            ((List.finRange L.length).take L₁.length).filter (fun i => decide (i ∈ T)) := by
          apply List.filter_congr; intro i hi
          have hlt := hlt_take i hi
          have hi0 : i ≠ i₀ := fun h => by have := congrArg Fin.val h; simp [i₀] at this; omega
          have hi1 : i ≠ i₁ := fun h => by have := congrArg Fin.val h; simp [i₁] at this; omega
          simp only [decide_eq_decide, Finset.mem_map, Equiv.coe_toEmbedding]
          exact ⟨fun ⟨x, hx, h⟩ => by
              have : x = i := τ.injective (h.trans (Equiv.swap_apply_of_ne_of_ne hi0 hi1).symm)
              exact this ▸ hx,
            fun h => ⟨i, h, Equiv.swap_apply_of_ne_of_ne hi0 hi1⟩⟩
        rw [hf_eq]
        apply List.map_congr_left; intro i hi
        have hlt := hlt_take i (List.mem_of_mem_filter hi)
        simp only [Function.comp_apply, List.get_eq_getElem, eqv, L, L']
        simp [List.getElem_append_left hlt]
      have hpost_eq :
          (((List.finRange L.length).drop (L₁.length + 2)).filter (fun i => decide (i ∈ T.map τ.toEmbedding))).map (L'.get ∘ eqv) =
          (((List.finRange L.length).drop (L₁.length + 2)).filter (fun i => decide (i ∈ T))).map L.get := by
        have hge_drop : ∀ i ∈ (List.finRange L.length).drop (L₁.length + 2), L₁.length + 2 ≤ i.1 := by
          intro i hi
          rcases List.mem_iff_getElem.mp hi with ⟨idx, hidx, rfl⟩
          simp
        have hf_eq : ((List.finRange L.length).drop (L₁.length + 2)).filter (fun i => decide (i ∈ T.map τ.toEmbedding)) =
            ((List.finRange L.length).drop (L₁.length + 2)).filter (fun i => decide (i ∈ T)) := by
          apply List.filter_congr; intro i hi
          have hge := hge_drop i hi
          have hi0 : i ≠ i₀ := fun h => by have := congrArg Fin.val h; simp [i₀] at this; omega
          have hi1 : i ≠ i₁ := fun h => by have := congrArg Fin.val h; simp [i₁] at this; omega
          simp only [decide_eq_decide, Finset.mem_map, Equiv.coe_toEmbedding]
          exact ⟨fun ⟨x, hx, h⟩ => by
              have : x = i := τ.injective (h.trans (Equiv.swap_apply_of_ne_of_ne hi0 hi1).symm)
              exact this ▸ hx,
            fun h => ⟨i, h, Equiv.swap_apply_of_ne_of_ne hi0 hi1⟩⟩
        rw [hf_eq]
        apply List.map_congr_left; intro i hi
        have hge := hge_drop i (List.mem_of_mem_filter hi)
        simp only [Function.comp_apply, List.get_eq_getElem, eqv, L, L']
        have heqv_i : ((Fin.castOrderIso hlen).toEquiv i).1 = i.1 := rfl
        simp only [heqv_i, List.getElem_append_right (show L₁.length ≤ i.1 by omega)]
        have hcons2 : ∀ (x y : Fin k × ℕ) (L₀ : List (Fin k × ℕ)) (d : ℕ) (hd : 2 ≤ d)
            (hlt' : d < (x :: y :: L₀).length), (x :: y :: L₀)[d]'hlt' = L₀[d - 2]'(by simp at hlt'; omega) := by
          intro x y L₀ d hd hlt'
          rcases d with _ | _ | d'
          · omega
          · omega
          · rfl
        rw [hcons2 b a L₂ (i.1 - L₁.length) (by omega), hcons2 a b L₂ (i.1 - L₁.length) (by omega)]
      by_cases h0 : i₀ ∈ T <;> by_cases h1 : i₁ ∈ T <;>
        simp only [hmem0, hmem1, h0, h1, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true,
          List.map_cons, Function.comp_apply, hL'_i0, hL'_i1, hpre_eq, hpost_eq,
          List.nil_append, List.cons_append]
    exact ⟨h1, h2⟩
  obtain ⟨hS1, hS2⟩ := hsplit_sub S
  obtain ⟨hC1, hC2⟩ := hsplit_sub Sᶜ
  have hinv_S := subsetInv_swap_adj S L₁.length hp
  rw [hcompl_eq, hmap_comp S, hinv_eqv]
  by_cases h0 : i₀ ∈ S <;> by_cases h1 : i₁ ∈ S
  · have hsame : S.map τ.toEmbedding = S := hinv_S.1 (by tauto)
    rw [hS1, hS2, hC1, hC2, hsame]
    simp only [h0, h1, Finset.mem_compl, not_true_eq_false, ↓reduceIte, List.append_nil,
      List.append_assoc, List.cons_append, List.nil_append]
    rw [pfaffianList_swap_adj hskew]; ring
  · have hinv1 : subsetInv (S.map τ.toEmbedding) = subsetInv S + 1 := hinv_S.2 h0 h1
    rw [hinv1, hS1, hS2, hC1, hC2]
    simp only [h0, h1, Finset.mem_compl, not_true_eq_false, not_false_eq_true, ↓reduceIte,
      List.append_nil, List.append_assoc, List.singleton_append, pow_succ]
    ring
  · have hinv1 : subsetInv S = subsetInv (S.map τ.toEmbedding) + 1 := by
      have hT := subsetInv_swap_adj (S.map τ.toEmbedding) L₁.length hp
      have h0T : i₀ ∈ S.map τ.toEmbedding := Finset.mem_map.mpr ⟨i₁, h1, Equiv.swap_apply_right i₀ i₁⟩
      have h1T : i₁ ∉ S.map τ.toEmbedding := by
        intro hm
        rcases Finset.mem_map.mp hm with ⟨x, hx, heq⟩
        have : x = i₀ := τ.injective (heq.trans (Equiv.swap_apply_left i₀ i₁).symm)
        exact h0 (this ▸ hx)
      have hmap2 : (S.map τ.toEmbedding).map τ.toEmbedding = S := by
        ext x; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
        exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, h⟩ => by
            have hzx : z = x := by rw [← h]; simp [τ]
            exact hzx ▸ hz,
          fun hx => ⟨τ x, ⟨x, hx, rfl⟩, by simp [τ]⟩⟩
      conv_lhs => rw [← hmap2]
      exact hT.2 h0T h1T
    rw [hinv1, hS1, hS2, hC1, hC2]
    simp only [h0, h1, Finset.mem_compl, not_true_eq_false, not_false_eq_true, ↓reduceIte,
      List.append_nil, List.append_assoc, List.singleton_append, pow_succ]
    ring
  · have hsame : S.map τ.toEmbedding = S := hinv_S.1 (by tauto)
    rw [hS1, hS2, hC1, hC2, hsame]
    simp only [h0, h1, Finset.mem_compl, not_false_eq_true, ↓reduceIte, List.append_nil,
      List.append_assoc, List.cons_append, List.nil_append]
    rw [wedgeCoeff_swap_adj]; ring

private lemma clusterFusion_swap_elem_list {k : ℕ} {A_intra : (Fin k × ℕ) → (Fin k × ℕ) → ℤ}
    (hskew : ∀ x y, A_intra y x = - A_intra x y) (α : Fin k → ℤ) {e : ℕ} (E : StrictPart e) :
    ∀ (L₁ A L₂ : List (Fin k × ℕ)) (a : Fin k × ℕ),
      clusterFusion A_intra α (L₁ ++ a :: A ++ L₂) E =
        (-1 : ℤ) ^ A.length * clusterFusion A_intra α (L₁ ++ A ++ a :: L₂) E := by
  intro L₁ A
  induction A generalizing L₁ with
  | nil => intro L₂ a; simp
  | cons b A' ih =>
    intro L₂ a
    calc clusterFusion A_intra α (L₁ ++ a :: b :: A' ++ L₂) E
        = - clusterFusion A_intra α (L₁ ++ b :: a :: A' ++ L₂) E := by
          simpa [List.append_assoc] using clusterFusion_swap_adj hskew α L₁ (A' ++ L₂) b a E
      _ = - ((-1 : ℤ) ^ A'.length * clusterFusion A_intra α ((L₁ ++ [b]) ++ A' ++ a :: L₂) E) := by
          have := ih (L₁ ++ [b]) L₂ a
          simpa [List.append_assoc] using congrArg Neg.neg this
      _ = (-1 : ℤ) ^ (b :: A').length * clusterFusion A_intra α (L₁ ++ (b :: A') ++ a :: L₂) E := by
          simp only [List.length_cons, pow_succ, List.append_assoc, List.singleton_append]
          ring

private lemma clusterFusion_swap_prefix {k : ℕ} {A_intra : (Fin k × ℕ) → (Fin k × ℕ) → ℤ}
    (hskew : ∀ x y, A_intra y x = - A_intra x y) (α : Fin k → ℤ) {e m : ℕ} (E : StrictPart e)
    (v : Fin m → Fin k × ℕ) (L₂ : List (Fin k × ℕ)) {i j : Fin m} (hlt : i < j) :
    clusterFusion A_intra α (List.ofFn (v ∘ Equiv.swap i j) ++ L₂) E =
      - clusterFusion A_intra α (List.ofFn v ++ L₂) E := by
  have ⟨hv_eq, hsw_eq⟩ := list_ofFn_split_two v hlt
  set Pre := (List.ofFn v).take i.1
  set Mid := ((List.ofFn v).drop (i.1 + 1)).take (j.1 - i.1 - 1)
  set Post := (List.ofFn v).drop (j.1 + 1)
  rw [hv_eq, hsw_eq]
  have h1 : (Pre ++ v j :: Mid ++ v i :: Post) ++ L₂ = Pre ++ v j :: Mid ++ v i :: (Post ++ L₂) := by
    simp [List.append_assoc]
  have h2 : (Pre ++ v i :: Mid ++ v j :: Post) ++ L₂ = Pre ++ v i :: Mid ++ v j :: (Post ++ L₂) := by
    simp [List.append_assoc]
  rw [h1, h2]
  have step1 := clusterFusion_swap_elem_list hskew α E Pre Mid (v i :: (Post ++ L₂)) (v j)
  have step2 := clusterFusion_swap_adj hskew α (Pre ++ Mid) (Post ++ L₂) (v i) (v j) E
  have step3 := clusterFusion_swap_elem_list hskew α E Pre Mid (v j :: (Post ++ L₂)) (v i)
  rw [step1, step2, step3]
  ring

private lemma clusterFusion_permute_prefix {k : ℕ} {A_intra : (Fin k × ℕ) → (Fin k × ℕ) → ℤ}
    (hskew : ∀ x y, A_intra y x = - A_intra x y) (α : Fin k → ℤ) {e m : ℕ} (E : StrictPart e)
    (v : Fin m → Fin k × ℕ) (L₂ : List (Fin k × ℕ)) (σ : Equiv.Perm (Fin m)) :
    clusterFusion A_intra α (List.ofFn (v ∘ σ) ++ L₂) E =
      (Equiv.Perm.sign σ : ℤ) * clusterFusion A_intra α (List.ofFn v ++ L₂) E := by
  induction σ using Equiv.Perm.swap_induction_on generalizing v with
  | one => simp
  | swap_mul f x y hne ih =>
    have hcomp : v ∘ (Equiv.swap x y * f) = (v ∘ Equiv.swap x y) ∘ f := rfl
    rw [hcomp, ih (v ∘ Equiv.swap x y)]
    have hswap : clusterFusion A_intra α (List.ofFn (v ∘ Equiv.swap x y) ++ L₂) E =
        - clusterFusion A_intra α (List.ofFn v ++ L₂) E := by
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact clusterFusion_swap_prefix hskew α E v L₂ hlt
      · rw [Equiv.swap_comm]; exact clusterFusion_swap_prefix hskew α E v L₂ hlt
    rw [hswap, map_mul, Equiv.Perm.sign_swap hne]
    push_cast; ring

/-- `twoPtFusionDef` evaluated on an arbitrary `m`-tuple of site-`0` modes `u : Fin m → ℕ`. -/
private def twoPtOnVec {e g m : ℕ} (u : Fin m → ℕ) (B' : StrictPart g) (A' : StrictPart e) : ℤ :=
  clusterFusion twoPtIntraZ ![(0 : ℤ), 1]
    ((List.ofFn fun k => ((0 : Fin 2), u k)) ++ (B'.1.sort (· ≤ ·)).map fun b => ((1 : Fin 2), b)) A'

private lemma twoPtOnVec_permute {e g m : ℕ} (u : Fin m → ℕ) (σ : Equiv.Perm (Fin m))
    (B' : StrictPart g) (A' : StrictPart e) :
    twoPtOnVec (u ∘ σ) B' A' = (Equiv.Perm.sign σ : ℤ) * twoPtOnVec u B' A' := by
  unfold twoPtOnVec
  exact clusterFusion_permute_prefix twoPtIntraZ_skew ![(0 : ℤ), 1] A'
    (fun k => ((0 : Fin 2), u k)) ((B'.1.sort (· ≤ ·)).map fun b => ((1 : Fin 2), b)) σ

private lemma twoPtOnVec_zero_of_not_injective {e g m : ℕ} (u : Fin m → ℕ)
    (hni : ¬ Function.Injective u) (B' : StrictPart g) (A' : StrictPart e) :
    twoPtOnVec u B' A' = 0 := by
  unfold Function.Injective at hni
  push Not at hni
  rcases hni with ⟨i, j, heq, hne⟩
  have hcomp : u ∘ Equiv.swap i j = u := by
    funext x
    by_cases h1 : x = i
    · subst h1; simp [heq]
    · by_cases h2 : x = j
      · subst h2; simp [heq]
      · simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hneg := twoPtOnVec_permute u (Equiv.swap i j) B' A'
  rw [hcomp, Equiv.Perm.sign_swap hne] at hneg
  norm_num at hneg
  omega

/-- Wedge product coefficient of `m` integer linear forms `f : Fin m → ℕ → ℤ` on basis element `H`. -/
private def wedgeExpandCoeff {m : ℕ} (f : Fin m → ℕ → ℤ) {h : ℕ} (H : StrictPart h) : ℤ :=
  if hlen : m = H.1.card then
    Matrix.det (Matrix.of fun r c : Fin H.1.card =>
      f ⟨r.1, by omega⟩ ((H.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort]; exact c.2)))
  else 0

private lemma sum_wedgeExpandCoeff_twoPtFusion {e g m M_u M_h : ℕ}
    (f : Fin m → ℕ → ℤ) (maxU : Fin m → ℕ)
    (hf_supp : ∀ k u, maxU k < u → f k u = 0)
    (hMu : ∀ k, maxU k < M_u)
    (hMh : ∑ k : Fin m, (2 * maxU k + 1) ≤ M_h)
    (B' : StrictPart g) (A' : StrictPart e) :
    ∑ h : Fin (M_h + 1), ∑ H : StrictPart h.1,
      wedgeExpandCoeff f H * twoPtFusionDef e g h.1 H B' A' =
    ∑ σ : Fin m → Fin M_u,
      (∏ k : Fin m, f k (σ k).1) * twoPtOnVec (fun k => (σ k).1) B' A' := by
  have list_getD_eq : ∀ (l : List ℕ) {i : ℕ} (hi : i < l.length), l.getD i 0 = l[i]'hi := by
    intro l i hi; simp [List.getD, List.getElem?_eq_getElem hi]
  -- Expand `wedgeExpandCoeff f H` as a sum over `τ : Perm (Fin m)` when `m = H.1.card`
  have hwc_exp : ∀ {h : ℕ} (H : StrictPart h) (hlen : m = H.1.card),
      wedgeExpandCoeff f H =
        ∑ τ : Equiv.Perm (Fin m),
          (Equiv.Perm.sign τ : ℤ) *
            ∏ k : Fin m, f k ((H.1.sort (· ≤ ·)).getD (τ k).1 0) := by
    intro h H hlen
    unfold wedgeExpandCoeff
    rw [dif_pos hlen, ← Matrix.det_transpose, Matrix.det_apply]
    let eqv : Fin H.1.card ≃ Fin m := (Fin.castOrderIso hlen.symm).toEquiv
    refine Finset.sum_bij (fun τ _ => eqv.symm.trans (τ.trans eqv))
      (fun _ _ => Finset.mem_univ _)
      (fun τ₁ _ τ₂ _ h => by
        ext x
        have := congrArg (fun p : Equiv.Perm (Fin m) => eqv.symm (p (eqv x))) h
        exact congrArg Fin.val (by simpa using this))
      (fun σ _ => ⟨eqv.trans (σ.trans eqv.symm), Finset.mem_univ _, by ext x; simp⟩)
      ?_
    intro τ _
    have hsign : Equiv.Perm.sign (eqv.symm.trans (τ.trans eqv)) = Equiv.Perm.sign τ := by
      have hconj : eqv.symm.trans (τ.trans eqv) = Equiv.permCongr eqv τ := by ext x; rfl
      rw [hconj, Equiv.Perm.sign_permCongr]
    rw [hsign, Units.smul_def, zsmul_eq_mul]
    congr 1
    rw [← Equiv.prod_comp eqv]
    apply Finset.prod_congr rfl; intro r _
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    have h1 : (eqv r).1 = r.1 := rfl
    have h2 : ((eqv.symm.trans (τ.trans eqv)) (eqv r)).1 = (τ r).1 := by simp [eqv]
    have hlt : (τ r).1 < (H.1.sort (· ≤ ·)).length := by rw [Finset.length_sort]; exact (τ r).2
    have hr_eq : (⟨r.1, by omega⟩ : Fin m) = eqv r := Fin.ext h1.symm
    rw [h2, list_getD_eq _ hlt, hr_eq]
  -- Restrict RHS to `GoodSig`: injective `σ` with `∀ k, (σ k).1 ≤ maxU k`
  set GoodSig : Finset (Fin m → Fin M_u) :=
    Finset.univ.filter fun σ => Function.Injective σ ∧ ∀ k : Fin m, (σ k).1 ≤ maxU k
  have hRHS_good :
      (∑ σ : Fin m → Fin M_u, (∏ k : Fin m, f k (σ k).1) * twoPtOnVec (fun k => (σ k).1) B' A') =
      ∑ σ ∈ GoodSig, (∏ k : Fin m, f k (σ k).1) * twoPtOnVec (fun k => (σ k).1) B' A' := by
    rw [← Finset.sum_subset (Finset.subset_univ GoodSig)]
    intro σ _ hnot
    simp only [GoodSig, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hnot
    by_cases hinj : Function.Injective σ
    · have hfail := hnot hinj
      push Not at hfail
      rcases hfail with ⟨k₀, hgt⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ k₀) (hf_supp k₀ _ hgt), zero_mul]
    · have hni : ¬ Function.Injective (fun k => (σ k).1) := fun h => hinj (fun a b hab => h (congrArg Fin.val hab))
      rw [twoPtOnVec_zero_of_not_injective _ hni, mul_zero]
  rw [hRHS_good]
  -- Rewrite LHS as sum over `GoodTriples` of `(h, H, τ)` with `m = H.1.card` and `∀ k, sort_H (τ k) ≤ maxU k`
  set GoodH : Finset (Σ h : Fin (M_h + 1), StrictPart h.1) :=
    (Finset.univ.sigma fun h : Fin (M_h + 1) => (Finset.univ : Finset (StrictPart h.1))).filter
      fun p => m = p.2.1.card
  set GoodTriples : Finset ((Σ h : Fin (M_h + 1), StrictPart h.1) × Equiv.Perm (Fin m)) :=
    (GoodH ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin m)))).filter
      fun q => ∀ k : Fin m, (q.1.2.1.sort (· ≤ ·)).getD (q.2 k).1 0 ≤ maxU k
  have hLHS_good :
      (∑ h : Fin (M_h + 1), ∑ H : StrictPart h.1,
        wedgeExpandCoeff f H * twoPtFusionDef e g h.1 H B' A') =
      ∑ q ∈ GoodTriples,
        (∏ k : Fin m, f k ((q.1.2.1.sort (· ≤ ·)).getD (q.2 k).1 0)) *
          twoPtOnVec (fun k => (q.1.2.1.sort (· ≤ ·)).getD (q.2 k).1 0) B' A' := by
    rw [← Finset.sum_sigma (s := (Finset.univ : Finset (Fin (M_h + 1))))
          (t := fun h : Fin (M_h + 1) => (Finset.univ : Finset (StrictPart h.1)))
          (f := fun p : Σ h : Fin (M_h + 1), StrictPart h.1 => wedgeExpandCoeff f p.2 * twoPtFusionDef e g p.1.1 p.2 B' A'),
        ← Finset.sum_subset (Finset.filter_subset (fun p : Σ h : Fin (M_h + 1), StrictPart h.1 => m = p.2.1.card) _)]
    · have hinner : ∀ p ∈ GoodH,
          wedgeExpandCoeff f p.2 * twoPtFusionDef e g p.1.1 p.2 B' A' =
          ∑ τ : Equiv.Perm (Fin m),
            (∏ k : Fin m, f k ((p.2.1.sort (· ≤ ·)).getD (τ k).1 0)) *
              twoPtOnVec (fun k => (p.2.1.sort (· ≤ ·)).getD (τ k).1 0) B' A' := by
        intro p hp
        have hlen : m = p.2.1.card := (Finset.mem_filter.mp hp).2
        rw [hwc_exp p.2 hlen, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro τ _
        have hbase : twoPtFusionDef e g p.1.1 p.2 B' A' =
            twoPtOnVec (fun k : Fin m => (p.2.1.sort (· ≤ ·)).getD k.1 0) B' A' := by
          unfold twoPtFusionDef twoPtOnVec
          dsimp only
          congr 2
          apply List.ext_getElem
          · simp [hlen]
          · intro idx hi1 hi2
            have hlt : idx < (p.2.1.sort (· ≤ ·)).length := by rw [Finset.length_sort, ← hlen]; simpa using hi2
            simp only [List.getElem_map, List.getElem_ofFn, list_getD_eq _ hlt]
        have hperm := twoPtOnVec_permute (fun k : Fin m => (p.2.1.sort (· ≤ ·)).getD k.1 0) τ B' A'
        change ((Equiv.Perm.sign τ : ℤ) * ∏ k : Fin m, f k ((p.2.1.sort (· ≤ ·)).getD (τ k).1 0)) *
            twoPtFusionDef e g p.1.1 p.2 B' A' =
          (∏ k : Fin m, f k ((p.2.1.sort (· ≤ ·)).getD (τ k).1 0)) *
            twoPtOnVec ((fun k : Fin m => (p.2.1.sort (· ≤ ·)).getD k.1 0) ∘ τ) B' A'
        rw [hbase, hperm]; ring
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_product']
      rw [← Finset.sum_subset (Finset.filter_subset
        (fun q : (Σ h : Fin (M_h + 1), StrictPart h.1) × Equiv.Perm (Fin m) =>
          ∀ k : Fin m, (q.1.2.1.sort (· ≤ ·)).getD (q.2 k).1 0 ≤ maxU k) _)]
      intro q hq hnot
      simp only [Finset.mem_filter, hq, true_and] at hnot
      push Not at hnot
      rcases hnot with ⟨k₀, hgt⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ k₀) (hf_supp k₀ _ hgt), zero_mul]
    · intro p _ hnot
      simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ, true_and] at hnot
      unfold wedgeExpandCoeff
      rw [dif_neg hnot, zero_mul]
  rw [hLHS_good]
  -- Bijection `GoodTriples ≃ GoodSig`
  refine Finset.sum_bij
    (fun q hq k => ⟨(q.1.2.1.sort (· ≤ ·)).getD (q.2 k).1 0,
      lt_of_le_of_lt ((Finset.mem_filter.mp hq).2 k) (hMu k)⟩)
    ?_ ?_ ?_ ?_
  · intro q hq
    have hmem_prod := (Finset.mem_filter.mp hq).1
    have hlen : m = q.1.2.1.card := (Finset.mem_filter.mp (Finset.mem_product.mp hmem_prod).1).2
    have hle := (Finset.mem_filter.mp hq).2
    simp only [GoodSig, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, hle⟩
    intro k₁ k₂ heq
    have hval := congrArg Fin.val heq
    dsimp only at hval
    have hlt1 : (q.2 k₁).1 < (q.1.2.1.sort (· ≤ ·)).length := by rw [Finset.length_sort, ← hlen]; exact (q.2 k₁).2
    have hlt2 : (q.2 k₂).1 < (q.1.2.1.sort (· ≤ ·)).length := by rw [Finset.length_sort, ← hlen]; exact (q.2 k₂).2
    rw [list_getD_eq _ hlt1, list_getD_eq _ hlt2] at hval
    have hinj := List.nodup_iff_injective_getElem.mp (Finset.sort_nodup q.1.2.1 (· ≤ ·))
    exact q.2.injective (Fin.ext (Fin.mk.inj (hinj (a₁ := ⟨(q.2 k₁).1, hlt1⟩) (a₂ := ⟨(q.2 k₂).1, hlt2⟩) hval)))
  · intro q₁ hq₁ q₂ hq₂ heq
    have hlen1 : m = q₁.1.2.1.card := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hq₁).1).1).2
    have hlen2 : m = q₂.1.2.1.card := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hq₂).1).1).2
    have hpt : ∀ k, (q₁.1.2.1.sort (· ≤ ·)).getD (q₁.2 k).1 0 = (q₂.1.2.1.sort (· ≤ ·)).getD (q₂.2 k).1 0 :=
      fun k => congrArg Fin.val (congrFun heq k)
    have hset : q₁.1.2.1 = q₂.1.2.1 := by
      ext x
      constructor
      · intro hx
        rcases List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hx) with ⟨idx, hidx, hxe⟩
        have hidx' : idx < m := by rw [hlen1, ← Finset.length_sort (r := (· ≤ ·))]; exact hidx
        let k := q₁.2.symm ⟨idx, hidx'⟩
        have h1 := hpt k
        have hlt1 : (q₁.2 k).1 < (q₁.1.2.1.sort (· ≤ ·)).length := by
          have hk : (q₁.2 k).1 = idx := by simp [k]
          rw [hk]; exact hidx
        have hlt2 : (q₂.2 k).1 < (q₂.1.2.1.sort (· ≤ ·)).length := by rw [Finset.length_sort, ← hlen2]; exact (q₂.2 k).2
        rw [list_getD_eq _ hlt1, list_getD_eq _ hlt2] at h1
        have hx' : x = (q₂.1.2.1.sort (· ≤ ·))[(q₂.2 k).1]'hlt2 := by rw [← hxe]; simpa [k] using h1
        rw [hx']
        exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
      · intro hx
        rcases List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hx) with ⟨idx, hidx, hxe⟩
        have hidx' : idx < m := by rw [hlen2, ← Finset.length_sort (r := (· ≤ ·))]; exact hidx
        let k := q₂.2.symm ⟨idx, hidx'⟩
        have h1 := (hpt k).symm
        have hlt2 : (q₂.2 k).1 < (q₂.1.2.1.sort (· ≤ ·)).length := by
          have hk : (q₂.2 k).1 = idx := by simp [k]
          rw [hk]; exact hidx
        have hlt1 : (q₁.2 k).1 < (q₁.1.2.1.sort (· ≤ ·)).length := by rw [Finset.length_sort, ← hlen1]; exact (q₁.2 k).2
        rw [list_getD_eq _ hlt2, list_getD_eq _ hlt1] at h1
        have hx' : x = (q₁.1.2.1.sort (· ≤ ·))[(q₁.2 k).1]'hlt1 := by rw [← hxe]; simpa [k] using h1
        rw [hx']
        exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    have hh_eq : q₁.1.1 = q₂.1.1 := Fin.ext (by rw [← q₁.1.2.2, ← q₂.1.2.2, hset])
    have hp_eq : q₁.1 = q₂.1 := by
      rcases q₁ with ⟨⟨h₁, H₁⟩, τ₁⟩
      rcases q₂ with ⟨⟨h₂, H₂⟩, τ₂⟩
      dsimp only at hh_eq hset
      subst hh_eq
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext hset))
    have hτ_eq : q₁.2 = q₂.2 := by
      ext k
      have h1 := hpt k
      have hlt1 : (q₁.2 k).1 < (q₁.1.2.1.sort (· ≤ ·)).length := by rw [Finset.length_sort, ← hlen1]; exact (q₁.2 k).2
      have hlt2 : (q₂.2 k).1 < (q₂.1.2.1.sort (· ≤ ·)).length := by rw [Finset.length_sort, ← hlen2]; exact (q₂.2 k).2
      rw [list_getD_eq _ hlt1, list_getD_eq _ hlt2] at h1
      have hlt2' : (q₂.2 k).1 < (q₁.1.2.1.sort (· ≤ ·)).length := by rw [hset]; exact hlt2
      have h1' : (q₁.1.2.1.sort (· ≤ ·))[(q₁.2 k).1]'hlt1 = (q₁.1.2.1.sort (· ≤ ·))[(q₂.2 k).1]'hlt2' := by
        simpa [hset] using h1
      have hinj := List.nodup_iff_injective_getElem.mp (Finset.sort_nodup q₁.1.2.1 (· ≤ ·))
      exact Fin.mk.inj (hinj (a₁ := ⟨(q₁.2 k).1, hlt1⟩) (a₂ := ⟨(q₂.2 k).1, hlt2'⟩) h1')
    exact Prod.ext hp_eq hτ_eq
  · intro σ hσ
    have hinj := (Finset.mem_filter.mp hσ).2.1
    have hle := (Finset.mem_filter.mp hσ).2.2
    let S : Finset ℕ := Finset.univ.image fun k : Fin m => (σ k).1
    have hS_card : S.card = m := by
      rw [Finset.card_image_of_injective _ (fun a b h => hinj (Fin.ext h))]; simp
    have hS_sum : ∑ x ∈ S, (2 * x + 1) = ∑ k : Fin m, (2 * (σ k).1 + 1) :=
      Finset.sum_image (fun a _ b _ h => hinj (Fin.ext h))
    have hS_le : ∑ x ∈ S, (2 * x + 1) ≤ M_h := by
      rw [hS_sum]
      exact le_trans (Finset.sum_le_sum fun k _ => by have := hle k; omega) hMh
    let h_fin : Fin (M_h + 1) := ⟨∑ x ∈ S, (2 * x + 1), by omega⟩
    let H : StrictPart h_fin.1 := ⟨S, rfl⟩
    let sortFn : Fin m → ℕ := fun idx => (S.sort (· ≤ ·))[idx.1]'(by rw [Finset.length_sort, hS_card]; exact idx.2)
    have hex : ∀ k : Fin m, ∃ idx : Fin m, sortFn idx = (σ k).1 := by
      intro k
      have hmem : (σ k).1 ∈ S.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
      rcases List.mem_iff_getElem.mp hmem with ⟨idx, hidx, heq⟩
      exact ⟨⟨idx, by rw [← hS_card, ← Finset.length_sort (r := (· ≤ ·))]; exact hidx⟩, heq⟩
    let toFun : Fin m → Fin m := fun k => (hex k).choose
    have htoFun_spec : ∀ k, sortFn (toFun k) = (σ k).1 := fun k => (hex k).choose_spec
    have htoFun_inj : Function.Injective toFun := fun a b h => hinj (Fin.ext (by rw [← htoFun_spec a, ← htoFun_spec b, h]))
    let τ : Equiv.Perm (Fin m) := Equiv.ofBijective toFun (Finite.injective_iff_bijective.mp htoFun_inj)
    have hgetD : ∀ k : Fin m, (S.sort (· ≤ ·)).getD (τ k).1 0 = (σ k).1 := by
      intro k
      have hlt : (τ k).1 < (S.sort (· ≤ ·)).length := by rw [Finset.length_sort, hS_card]; exact (τ k).2
      rw [list_getD_eq _ hlt]
      exact htoFun_spec k
    refine ⟨(⟨h_fin, H⟩, τ), ?_, ?_⟩
    · simp only [GoodTriples, GoodH, Finset.mem_filter, Finset.mem_product, Finset.mem_sigma,
        Finset.mem_univ, true_and, and_true]
      exact ⟨hS_card.symm, fun k => by change (S.sort (· ≤ ·)).getD (τ k).1 0 ≤ maxU k; rw [hgetD k]; exact hle k⟩
    · funext k; exact Fin.ext (hgetD k)
  · intro q _; rfl

/-- The `i`-th element of `S : Finset (Fin n)` in increasing order. -/
private def sortedIdx {n : ℕ} (S : Finset (Fin n)) : Fin S.card → Fin n :=
  fun i => (sublistVec id S)[i.1]'(by rw [sublistVec_length]; exact i.2)

private lemma sublistVec_eq_ofFn_sortedIdx {α : Type} {n : ℕ} (v : Fin n → α) (S : Finset (Fin n)) :
    sublistVec v S = List.ofFn (v ∘ sortedIdx S) := by
  apply List.ext_getElem
  · simp [sublistVec_length]
  · intro k hk1 hk2
    have hlt : k < (sublistVec id S).length := by rw [sublistVec_length]; simpa [sublistVec_length] using hk1
    have hmap : sublistVec v S = (sublistVec id S).map v := by unfold sublistVec; simp
    simp only [hmap, List.getElem_map, List.getElem_ofFn, Function.comp_apply, sortedIdx]

private lemma sortedIdx_mem {n : ℕ} (S : Finset (Fin n)) (i : Fin S.card) : sortedIdx S i ∈ S := by
  have hmem : sortedIdx S i ∈ sublistVec id S := List.getElem_mem _
  rcases sublistVec_mem hmem with ⟨x, hx, hxe⟩
  exact hxe ▸ hx

private lemma sortedIdx_injective {n : ℕ} (S : Finset (Fin n)) : Function.Injective (sortedIdx S) := by
  have hnd : (sublistVec id S).Nodup := by
    unfold sublistVec
    rw [List.map_id]
    exact (List.nodup_finRange n).filter _
  intro a b hab
  have hinj := List.nodup_iff_injective_getElem.mp hnd
  exact Fin.ext (Fin.mk.inj (hinj (a₁ := ⟨a.1, by rw [sublistVec_length]; exact a.2⟩)
    (a₂ := ⟨b.1, by rw [sublistVec_length]; exact b.2⟩) hab))

private lemma sortedIdx_surj {n : ℕ} (S : Finset (Fin n)) {x : Fin n} (hx : x ∈ S) :
    ∃ i : Fin S.card, sortedIdx S i = x := by
  have hmem : x ∈ sublistVec id S := by
    unfold sublistVec
    rw [List.map_id, List.mem_filter]
    exact ⟨List.mem_finRange x, decide_eq_true hx⟩
  rcases List.mem_iff_getElem.mp hmem with ⟨idx, hidx, hxe⟩
  exact ⟨⟨idx, by rwa [sublistVec_length] at hidx⟩, hxe⟩

private lemma sortedIdx_univ (n : ℕ) (i : Fin (Finset.univ : Finset (Fin n)).card) :
    (sortedIdx (Finset.univ : Finset (Fin n)) i).1 = i.1 := by
  have hsub : sublistVec (id : Fin n → Fin n) Finset.univ = List.finRange n := by
    unfold sublistVec; simp
  simp only [sortedIdx, hsub, List.getElem_finRange, Fin.val_cast]

/-- Exact expansion of `∑ h ≤ M_h, ∑ H, wedgeExpandCoeff f H * twoPtFusionDef e g h H B' A'`. -/
private lemma twoPtFusion_wedge_expand {e g m M_u M_h : ℕ}
    (f : Fin m → ℕ → ℤ) (maxU : Fin m → ℕ)
    (hf_supp : ∀ k u, maxU k < u → f k u = 0)
    (hMu : ∀ k, maxU k < M_u)
    (hMh : ∑ k : Fin m, (2 * maxU k + 1) ≤ M_h)
    (B' : StrictPart g) (A' : StrictPart e) :
    let q := B'.1.card
    let p := A'.1.card
    let b' : Fin q → ℕ := fun j => (B'.1.sort (· ≤ ·))[j.1]'(by rw [Finset.length_sort]; exact j.2)
    let a' : Fin p → ℕ := fun c => (A'.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort]; exact c.2)
    let P : Fin m → ℕ → ℤ := fun k bv => ∑ u : Fin M_u, f k u.1 * twoPtKernelZ u.1 bv
    ∑ h : Fin (M_h + 1), ∑ H : StrictPart h.1,
      wedgeExpandCoeff f H * twoPtFusionDef e g h.1 H B' A' =
    ∑ S₀ : Finset (Fin m), ∑ S₁ : Finset (Fin q),
      (-1 : ℤ) ^ (subsetInv S₀ + subsetInv S₁ + S₁.card * S₀ᶜ.card) *
      (if hr : S₀.card = S₁.card then
        (-1 : ℤ) ^ (S₀.card * (S₀.card - 1) / 2) *
          ∑ β : Equiv.Perm (Fin S₀.card), (Equiv.Perm.sign β : ℤ) *
            ∏ a : Fin S₀.card, P (sortedIdx S₀ a) (b' (sortedIdx S₁ (Fin.cast hr (β a))))
       else 0) *
      (if ht : S₀ᶜ.card + S₁ᶜ.card = p then
        ∑ τ : Equiv.Perm (Fin (S₀ᶜ.card + S₁ᶜ.card)), (Equiv.Perm.sign τ : ℤ) *
          (∏ a : Fin S₀ᶜ.card, f (sortedIdx S₀ᶜ a) (a' (Fin.cast ht (τ (Fin.castAdd S₁ᶜ.card a))))) *
          (∏ b : Fin S₁ᶜ.card,
            (Nat.choose (a' (Fin.cast ht (τ (Fin.natAdd S₀ᶜ.card b)))) (b' (sortedIdx S₁ᶜ b)) : ℤ))
       else 0) := by
  dsimp only
  set q := B'.1.card
  set p := A'.1.card
  set b' : Fin q → ℕ := fun j => (B'.1.sort (· ≤ ·))[j.1]'(by rw [Finset.length_sort]; exact j.2)
  set a' : Fin p → ℕ := fun c => (A'.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort]; exact c.2)
  set P : Fin m → ℕ → ℤ := fun k bv => ∑ u : Fin M_u, f k u.1 * twoPtKernelZ u.1 bv
  rw [sum_wedgeExpandCoeff_twoPtFusion f maxU hf_supp hMu hMh B' A']
  -- Step 1: Rewrite `twoPtOnVec` by splitting `S` into `(S₀, S₁)`
  have hL1 : (B'.1.sort (· ≤ ·)).map (fun b => ((1 : Fin 2), b)) = List.ofFn (fun j : Fin q => ((1 : Fin 2), b' j)) := by
    apply List.ext_getElem
    · simp [q]
    · intro k hk1 hk2; simp [b']
  have hsplit_vec : ∀ σ : Fin m → Fin M_u,
      twoPtOnVec (fun k => (σ k).1) B' A' =
      ∑ S₀ : Finset (Fin m), ∑ S₁ : Finset (Fin q),
        (-1 : ℤ) ^ (subsetInv S₀ + subsetInv S₁ + S₁.card * S₀ᶜ.card) *
        pfaffianList twoPtIntraZ
          (List.ofFn (fun a : Fin S₀.card => ((0 : Fin 2), (σ (sortedIdx S₀ a)).1)) ++
           List.ofFn (fun b : Fin S₁.card => ((1 : Fin 2), b' (sortedIdx S₁ b)))) *
        wedgeCoeff ![(0 : ℤ), 1]
          (List.ofFn (fun a : Fin S₀ᶜ.card => ((0 : Fin 2), (σ (sortedIdx S₀ᶜ a)).1)) ++
           List.ofFn (fun b : Fin S₁ᶜ.card => ((1 : Fin 2), b' (sortedIdx S₁ᶜ b)))) A' := by
    intro σ
    unfold twoPtOnVec clusterFusion
    rw [hL1]
    set L₀ : List (Fin 2 × ℕ) := List.ofFn (fun k : Fin m => ((0 : Fin 2), (σ k).1))
    set L₁ : List (Fin 2 × ℕ) := List.ofFn (fun j : Fin q => ((1 : Fin 2), b' j))
    have hlen0 : L₀.length = m := List.length_ofFn
    have hlen1 : L₁.length = q := List.length_ofFn
    let e_app : Fin (L₀ ++ L₁).length ≃ Fin (L₀.length + L₁.length) :=
      (Fin.castOrderIso List.length_append).toEquiv
    let e0 : Fin L₀.length ≃ Fin m := (Fin.castOrderIso hlen0).toEquiv
    let e1 : Fin L₁.length ≃ Fin q := (Fin.castOrderIso hlen1).toEquiv
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_bij
      (fun S _ => ((leftPart (S.map e_app.toEmbedding)).map e0.toEmbedding,
                   (rightPart (S.map e_app.toEmbedding)).map e1.toEmbedding))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro S₁ _ S₂ _ heq
      have hL : leftPart (S₁.map e_app.toEmbedding) = leftPart (S₂.map e_app.toEmbedding) :=
        Finset.map_injective e0.toEmbedding (congrArg Prod.fst heq)
      have hR : rightPart (S₁.map e_app.toEmbedding) = rightPart (S₂.map e_app.toEmbedding) :=
        Finset.map_injective e1.toEmbedding (congrArg Prod.snd heq)
      apply Finset.map_injective e_app.toEmbedding
      ext x
      by_cases hlt : x.1 < L₀.length
      · have hx : x = Fin.castAdd L₁.length ⟨x.1, hlt⟩ := Fin.ext rfl
        rw [hx, ← mem_leftPart, ← mem_leftPart, hL]
      · have hx : x = Fin.natAdd L₀.length ⟨x.1 - L₀.length, by omega⟩ :=
          Fin.ext (by simp [Fin.natAdd]; omega)
        rw [hx, ← mem_rightPart, ← mem_rightPart, hR]
    · intro ⟨S₀, S₁⟩ _
      let S₀' := S₀.map e0.symm.toEmbedding
      let S₁' := S₁.map e1.symm.toEmbedding
      let T : Finset (Fin (L₀.length + L₁.length)) :=
        S₀'.image (Fin.castAdd L₁.length) ∪ S₁'.image (Fin.natAdd L₀.length)
      refine ⟨T.map e_app.symm.toEmbedding, Finset.mem_univ _, ?_⟩
      have hTe : (T.map e_app.symm.toEmbedding).map e_app.toEmbedding = T := by ext x; simp
      rw [hTe]
      have hL : leftPart T = S₀' := by
        ext i; simp only [T, mem_leftPart, Finset.mem_union, Finset.mem_image,
          (Fin.castAdd_injective L₀.length L₁.length).eq_iff, exists_eq_right]
        exact ⟨fun h => h.elim id fun ⟨j, _, heq⟩ => by
          have := congrArg Fin.val heq; simp only [Fin.val_castAdd, Fin.val_natAdd] at this; omega, Or.inl⟩
      have hR : rightPart T = S₁' := by
        ext j; simp only [T, mem_rightPart, Finset.mem_union, Finset.mem_image,
          (Fin.natAdd_injective L₁.length L₀.length).eq_iff, exists_eq_right]
        exact ⟨fun h => h.elim (fun ⟨i, _, heq⟩ => by
          have := congrArg Fin.val heq; simp only [Fin.val_castAdd, Fin.val_natAdd] at this; omega) id, Or.inr⟩
      rw [hL, hR]
      exact Prod.ext (by ext x; simp [S₀']) (by ext x; simp [S₁'])
    · intro S _
      have hsp := sublistVec_append_eq L₀ L₁ S
      dsimp only at hsp
      set T₀ := leftPart (S.map e_app.toEmbedding)
      set T₁ := rightPart (S.map e_app.toEmbedding)
      have hinv_e0 : subsetInv (T₀.map e0.toEmbedding) = subsetInv T₀ := by
        unfold subsetInv; rw [Finset.sum_map]
        apply Finset.sum_congr rfl; intro x _
        have hf : (T₀.map e0.toEmbedding)ᶜ.filter (· < e0 x) = (T₀ᶜ.filter (· < x)).map e0.toEmbedding := by
          ext y; simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_map, Equiv.coe_toEmbedding]
          constructor
          · rintro ⟨hy, hlt⟩
            have hlt_v : y.1 < (e0 x).1 := hlt
            exact ⟨e0.symm y, ⟨fun hm => hy ⟨e0.symm y, hm, by simp⟩,
              Fin.mk_lt_mk.mpr (by simpa [e0] using hlt_v)⟩, by simp⟩
          · rintro ⟨z, ⟨hz, hlt⟩, rfl⟩
            exact ⟨fun ⟨w, hw, heq⟩ => hz (e0.injective heq ▸ hw), Fin.mk_lt_mk.mpr (by simpa [e0] using hlt)⟩
        simp only [Equiv.coe_toEmbedding]; rw [hf, Finset.card_map]
      have hinv_e1 : subsetInv (T₁.map e1.toEmbedding) = subsetInv T₁ := by
        unfold subsetInv; rw [Finset.sum_map]
        apply Finset.sum_congr rfl; intro x _
        have hf : (T₁.map e1.toEmbedding)ᶜ.filter (· < e1 x) = (T₁ᶜ.filter (· < x)).map e1.toEmbedding := by
          ext y; simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_map, Equiv.coe_toEmbedding]
          constructor
          · rintro ⟨hy, hlt⟩
            have hlt_v : y.1 < (e1 x).1 := hlt
            exact ⟨e1.symm y, ⟨fun hm => hy ⟨e1.symm y, hm, by simp⟩,
              Fin.mk_lt_mk.mpr (by simpa [e1] using hlt_v)⟩, by simp⟩
          · rintro ⟨z, ⟨hz, hlt⟩, rfl⟩
            exact ⟨fun ⟨w, hw, heq⟩ => hz (e1.injective heq ▸ hw), Fin.mk_lt_mk.mpr (by simpa [e1] using hlt)⟩
        simp only [Equiv.coe_toEmbedding]; rw [hf, Finset.card_map]
      have hcard_c0 : (T₀.map e0.toEmbedding)ᶜ.card = T₀ᶜ.card := by
        rw [Finset.card_compl, Finset.card_compl, Finset.card_map, Fintype.card_fin, Fintype.card_fin]
        exact congrArg (· - T₀.card) hlen0.symm
      have hsub_e0 : ∀ U : Finset (Fin L₀.length),
          sublistVec L₀.get U =
            List.ofFn (fun a : Fin (U.map e0.toEmbedding).card =>
              ((0 : Fin 2), (σ (sortedIdx (U.map e0.toEmbedding) a)).1)) := by
        intro U
        change sublistVec L₀.get U = List.ofFn ((fun k => ((0 : Fin 2), (σ k).1)) ∘ sortedIdx (U.map e0.toEmbedding))
        rw [← sublistVec_eq_ofFn_sortedIdx]
        unfold sublistVec
        have hfr : List.finRange m = (List.finRange L₀.length).map e0 := by
          apply List.ext_getElem; · simp [hlen0]
          · intro idx hi1 hi2; apply Fin.ext; simp [e0]
        rw [hfr, List.filter_map, List.map_map]
        have hp : ((fun i : Fin m => decide (i ∈ U.map e0.toEmbedding)) ∘ e0) = (fun i => decide (i ∈ U)) := by
          funext i; simp
        rw [hp]
        apply List.map_congr_left; intro i _
        simp only [Function.comp_apply, List.get_eq_getElem, L₀, List.getElem_ofFn, e0]
        rfl
      have hsub_e1 : ∀ U : Finset (Fin L₁.length),
          sublistVec L₁.get U =
            List.ofFn (fun b : Fin (U.map e1.toEmbedding).card =>
              ((1 : Fin 2), b' (sortedIdx (U.map e1.toEmbedding) b))) := by
        intro U
        change sublistVec L₁.get U = List.ofFn ((fun j => ((1 : Fin 2), b' j)) ∘ sortedIdx (U.map e1.toEmbedding))
        rw [← sublistVec_eq_ofFn_sortedIdx]
        unfold sublistVec
        have hfr : List.finRange q = (List.finRange L₁.length).map e1 := by
          apply List.ext_getElem; · simp [hlen1]
          · intro idx hi1 hi2; apply Fin.ext; simp [e1]
        rw [hfr, List.filter_map, List.map_map]
        have hp : ((fun j : Fin q => decide (j ∈ U.map e1.toEmbedding)) ∘ e1) = (fun j => decide (j ∈ U)) := by
          funext j; simp
        rw [hp]
        apply List.map_congr_left; intro j _
        simp only [Function.comp_apply, List.get_eq_getElem, L₁, List.getElem_ofFn, e1]
        rfl
      have hc0 : T₀ᶜ.map e0.toEmbedding = (T₀.map e0.toEmbedding)ᶜ := by
        ext x; simp only [Finset.mem_map, Finset.mem_compl, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨a, ha, rfl⟩ ⟨b, hb, heq⟩; exact ha (e0.injective heq ▸ hb)
        · intro hx; exact ⟨e0.symm x, fun hm => hx ⟨e0.symm x, hm, by simp⟩, by simp⟩
      have hc1 : T₁ᶜ.map e1.toEmbedding = (T₁.map e1.toEmbedding)ᶜ := by
        ext x; simp only [Finset.mem_map, Finset.mem_compl, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨a, ha, rfl⟩ ⟨b, hb, heq⟩; exact ha (e1.injective heq ▸ hb)
        · intro hx; exact ⟨e1.symm x, fun hm => hx ⟨e1.symm x, hm, by simp⟩, by simp⟩
      have hlist_c0 :
          List.ofFn (fun a : Fin (T₀ᶜ.map e0.toEmbedding).card =>
            ((0 : Fin 2), (σ (sortedIdx (T₀ᶜ.map e0.toEmbedding) a)).1)) =
          List.ofFn (fun a : Fin (T₀.map e0.toEmbedding)ᶜ.card =>
            ((0 : Fin 2), (σ (sortedIdx (T₀.map e0.toEmbedding)ᶜ a)).1)) := by
        generalize hA : (T₀.map e0.toEmbedding)ᶜ = A at hc0 ⊢
        rw [hc0]
      have hlist_c1 :
          List.ofFn (fun b : Fin (T₁ᶜ.map e1.toEmbedding).card =>
            ((1 : Fin 2), b' (sortedIdx (T₁ᶜ.map e1.toEmbedding) b))) =
          List.ofFn (fun b : Fin (T₁.map e1.toEmbedding)ᶜ.card =>
            ((1 : Fin 2), b' (sortedIdx (T₁.map e1.toEmbedding)ᶜ b))) := by
        generalize hA : (T₁.map e1.toEmbedding)ᶜ = A at hc1 ⊢
        rw [hc1]
      have hcard_t1 : (T₁.map e1.toEmbedding).card = T₁.card := Finset.card_map e1.toEmbedding
      rw [hsp.1, hsp.2.1, hsp.2.2, subsetInv_split, ← hinv_e0, ← hinv_e1, ← hcard_t1,
        ← hcard_c0, hsub_e0 T₀, hsub_e1 T₁, hsub_e0 T₀ᶜ, hsub_e1 T₁ᶜ, hlist_c0, hlist_c1]
  conv_lhs =>
    arg 2; ext σ
    rw [hsplit_vec, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro S₀ _
  conv_lhs =>
    arg 2; ext σ
    rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro S₁ _
  -- Step 2: Factor `∑ σ` over `u_in : Fin S₀.card → Fin M_u` and `u_out : Fin S₀ᶜ.card → Fin M_u`
  have hfactor_σ :
      (∑ σ : Fin m → Fin M_u,
        (∏ k : Fin m, f k (σ k).1) *
          ((-1 : ℤ) ^ (subsetInv S₀ + subsetInv S₁ + S₁.card * S₀ᶜ.card) *
            pfaffianList twoPtIntraZ
              (List.ofFn (fun a : Fin S₀.card => ((0 : Fin 2), (σ (sortedIdx S₀ a)).1)) ++
               List.ofFn (fun b : Fin S₁.card => ((1 : Fin 2), b' (sortedIdx S₁ b)))) *
            wedgeCoeff ![(0 : ℤ), 1]
              (List.ofFn (fun a : Fin S₀ᶜ.card => ((0 : Fin 2), (σ (sortedIdx S₀ᶜ a)).1)) ++
               List.ofFn (fun b : Fin S₁ᶜ.card => ((1 : Fin 2), b' (sortedIdx S₁ᶜ b)))) A')) =
      (-1 : ℤ) ^ (subsetInv S₀ + subsetInv S₁ + S₁.card * S₀ᶜ.card) *
      (∑ u_in : Fin S₀.card → Fin M_u,
        (∏ a : Fin S₀.card, f (sortedIdx S₀ a) (u_in a).1) *
        pfaffianList twoPtIntraZ
          (List.ofFn (fun a : Fin S₀.card => ((0 : Fin 2), (u_in a).1)) ++
           List.ofFn (fun b : Fin S₁.card => ((1 : Fin 2), b' (sortedIdx S₁ b))))) *
      (∑ u_out : Fin S₀ᶜ.card → Fin M_u,
        (∏ a : Fin S₀ᶜ.card, f (sortedIdx S₀ᶜ a) (u_out a).1) *
        wedgeCoeff ![(0 : ℤ), 1]
          (List.ofFn (fun a : Fin S₀ᶜ.card => ((0 : Fin 2), (u_out a).1)) ++
           List.ofFn (fun b : Fin S₁ᶜ.card => ((1 : Fin 2), b' (sortedIdx S₁ᶜ b)))) A') := by
    rw [mul_assoc, Finset.sum_mul_sum, ← Fintype.sum_prod_type', Finset.mul_sum]
    symm
    refine Finset.sum_bij
      (fun (pair : (Fin S₀.card → Fin M_u) × (Fin S₀ᶜ.card → Fin M_u)) _ k =>
        if hk : k ∈ S₀ then pair.1 (sortedIdx_surj S₀ hk).choose
        else pair.2 (sortedIdx_surj S₀ᶜ (Finset.mem_compl.mpr hk)).choose)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro p₁ _ p₂ _ heq
      refine Prod.ext (funext fun a => ?_) (funext fun a => ?_)
      · have h := congrFun heq (sortedIdx S₀ a)
        have hmem := sortedIdx_mem S₀ a
        simp only [dif_pos hmem] at h
        have hch : (sortedIdx_surj S₀ hmem).choose = a :=
          sortedIdx_injective S₀ (sortedIdx_surj S₀ hmem).choose_spec
        rwa [hch] at h
      · have h := congrFun heq (sortedIdx S₀ᶜ a)
        have hmem := sortedIdx_mem S₀ᶜ a
        have hnot : sortedIdx S₀ᶜ a ∉ S₀ := Finset.mem_compl.mp hmem
        simp only [dif_neg hnot] at h
        have hch : (sortedIdx_surj S₀ᶜ (Finset.mem_compl.mpr hnot)).choose = a :=
          sortedIdx_injective S₀ᶜ (sortedIdx_surj S₀ᶜ (Finset.mem_compl.mpr hnot)).choose_spec
        rwa [hch] at h
    · intro σ _
      refine ⟨(fun a => σ (sortedIdx S₀ a), fun a => σ (sortedIdx S₀ᶜ a)), Finset.mem_univ _, ?_⟩
      funext k
      by_cases hk : k ∈ S₀
      · simp only [dif_pos hk, (sortedIdx_surj S₀ hk).choose_spec]
      · simp only [dif_neg hk, (sortedIdx_surj S₀ᶜ (Finset.mem_compl.mpr hk)).choose_spec]
    · intro pair _
      dsimp only
      have hin : ∀ a : Fin S₀.card,
          (if hk : sortedIdx S₀ a ∈ S₀ then pair.1 (sortedIdx_surj S₀ hk).choose
           else pair.2 (sortedIdx_surj S₀ᶜ (Finset.mem_compl.mpr hk)).choose) = pair.1 a := by
        intro a
        have hmem := sortedIdx_mem S₀ a
        rw [dif_pos hmem]
        exact congrArg pair.1 (sortedIdx_injective S₀ (sortedIdx_surj S₀ hmem).choose_spec)
      have hout : ∀ a : Fin S₀ᶜ.card,
          (if hk : sortedIdx S₀ᶜ a ∈ S₀ then pair.1 (sortedIdx_surj S₀ hk).choose
           else pair.2 (sortedIdx_surj S₀ᶜ (Finset.mem_compl.mpr hk)).choose) = pair.2 a := by
        intro a
        have hmem := sortedIdx_mem S₀ᶜ a
        have hnot : sortedIdx S₀ᶜ a ∉ S₀ := Finset.mem_compl.mp hmem
        rw [dif_neg hnot]
        exact congrArg pair.2 (sortedIdx_injective S₀ᶜ (sortedIdx_surj S₀ᶜ (Finset.mem_compl.mpr hnot)).choose_spec)
      have hprod_split :
          (∏ k : Fin m, f k (if hk : k ∈ S₀ then pair.1 (sortedIdx_surj S₀ hk).choose
              else pair.2 (sortedIdx_surj S₀ᶜ (Finset.mem_compl.mpr hk)).choose).1) =
          (∏ a : Fin S₀.card, f (sortedIdx S₀ a) (pair.1 a).1) *
          (∏ a : Fin S₀ᶜ.card, f (sortedIdx S₀ᶜ a) (pair.2 a).1) := by
        rw [← Finset.prod_mul_prod_compl S₀]
        congr 1
        · symm
          refine Finset.prod_bij (fun a _ => sortedIdx S₀ a)
            (fun a _ => sortedIdx_mem S₀ a)
            (fun _ _ _ _ h => sortedIdx_injective S₀ h)
            (fun k hk => by rcases sortedIdx_surj S₀ hk with ⟨a, rfl⟩; exact ⟨a, Finset.mem_univ _, rfl⟩)
            (fun a _ => by rw [hin a])
        · symm
          refine Finset.prod_bij (fun a _ => sortedIdx S₀ᶜ a)
            (fun a _ => sortedIdx_mem S₀ᶜ a)
            (fun _ _ _ _ h => sortedIdx_injective S₀ᶜ h)
            (fun k hk => by rcases sortedIdx_surj S₀ᶜ hk with ⟨a, rfl⟩; exact ⟨a, Finset.mem_univ _, rfl⟩)
            (fun a _ => by rw [hout a])
      rw [hprod_split]
      simp_rw [hin, hout]
      ring
  rw [hfactor_σ]
  congr 1
  · congr 1
    -- Step 3: Evaluate the inner Pfaffian sum via `pfaffianList_bipartite(_ne)` + `Fintype.prod_sum`
    by_cases hr : S₀.card = S₁.card
    · rw [dif_pos hr]
      have hpf : ∀ u_in : Fin S₀.card → Fin M_u,
          pfaffianList twoPtIntraZ
            (List.ofFn (fun a : Fin S₀.card => ((0 : Fin 2), (u_in a).1)) ++
             List.ofFn (fun b : Fin S₁.card => ((1 : Fin 2), b' (sortedIdx S₁ b)))) =
          (-1 : ℤ) ^ (S₀.card * (S₀.card - 1) / 2) *
            ∑ β : Equiv.Perm (Fin S₀.card), (Equiv.Perm.sign β : ℤ) *
              ∏ a : Fin S₀.card, twoPtKernelZ (u_in a).1 (b' (sortedIdx S₁ (Fin.cast hr (β a)))) := by
        intro u_in
        have hlist1 :
            List.ofFn (fun b : Fin S₁.card => ((1 : Fin 2), b' (sortedIdx S₁ b))) =
            List.ofFn (fun b : Fin S₀.card => ((1 : Fin 2), b' (sortedIdx S₁ (Fin.cast hr b)))) := by
          apply List.ext_getElem
          · simp [hr]
          · intro idx hi1 hi2; simp
        rw [hlist1, pfaffianList_bipartite twoPtIntraZ
          (fun a : Fin S₀.card => ((0 : Fin 2), (u_in a).1))
          (fun b : Fin S₀.card => ((1 : Fin 2), b' (sortedIdx S₁ (Fin.cast hr b))))
          (fun _ _ => by simp [twoPtIntraZ]) (fun _ _ => by simp [twoPtIntraZ])]
        congr 1
        rw [← Matrix.det_transpose, Matrix.det_apply]
        apply Finset.sum_congr rfl; intro β _
        rw [Units.smul_def, zsmul_eq_mul]
        congr 1
      simp_rw [hpf]
      have hpull :
          (∑ u_in : Fin S₀.card → Fin M_u,
            (∏ a : Fin S₀.card, f (sortedIdx S₀ a) (u_in a).1) *
              ((-1 : ℤ) ^ (S₀.card * (S₀.card - 1) / 2) *
                ∑ β : Equiv.Perm (Fin S₀.card), (Equiv.Perm.sign β : ℤ) *
                  ∏ a : Fin S₀.card, twoPtKernelZ (u_in a).1 (b' (sortedIdx S₁ (Fin.cast hr (β a)))))) =
          (-1 : ℤ) ^ (S₀.card * (S₀.card - 1) / 2) *
            ∑ β : Equiv.Perm (Fin S₀.card), (Equiv.Perm.sign β : ℤ) *
              ∑ u_in : Fin S₀.card → Fin M_u,
                ∏ a : Fin S₀.card,
                  f (sortedIdx S₀ a) (u_in a).1 * twoPtKernelZ (u_in a).1 (b' (sortedIdx S₁ (Fin.cast hr (β a)))) := by
        conv_lhs =>
          arg 2; ext u_in
          rw [mul_left_comm, Finset.mul_sum]
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro β _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro u_in _
        rw [mul_left_comm, ← Finset.prod_mul_distrib]
      rw [hpull]
      congr 1
      apply Finset.sum_congr rfl; intro β _
      congr 1
      rw [← Fintype.prod_sum (f := fun a (u : Fin M_u) =>
        f (sortedIdx S₀ a) u.1 * twoPtKernelZ u.1 (b' (sortedIdx S₁ (Fin.cast hr (β a)))))]
    · rw [dif_neg hr]
      apply Finset.sum_eq_zero; intro u_in _
      rw [pfaffianList_bipartite_ne twoPtIntraZ
        (fun a : Fin S₀.card => ((0 : Fin 2), (u_in a).1))
        (fun b : Fin S₁.card => ((1 : Fin 2), b' (sortedIdx S₁ b)))
        (fun _ _ => by simp [twoPtIntraZ]) (fun _ _ => by simp [twoPtIntraZ]) hr, mul_zero]
  · -- Step 4: Evaluate the outer `wedgeCoeff` sum via `Matrix.det_apply` + `Fintype.prod_sum`
    by_cases ht : S₀ᶜ.card + S₁ᶜ.card = p
    · rw [dif_pos ht]
      have hwc : ∀ u_out : Fin S₀ᶜ.card → Fin M_u,
          wedgeCoeff ![(0 : ℤ), 1]
            (List.ofFn (fun a : Fin S₀ᶜ.card => ((0 : Fin 2), (u_out a).1)) ++
             List.ofFn (fun b : Fin S₁ᶜ.card => ((1 : Fin 2), b' (sortedIdx S₁ᶜ b)))) A' =
          ∑ τ : Equiv.Perm (Fin (S₀ᶜ.card + S₁ᶜ.card)), (Equiv.Perm.sign τ : ℤ) *
            (∏ a : Fin S₀ᶜ.card,
              if a' (Fin.cast ht (τ (Fin.castAdd S₁ᶜ.card a))) = (u_out a).1 then (1 : ℤ) else 0) *
            (∏ b : Fin S₁ᶜ.card,
              (Nat.choose (a' (Fin.cast ht (τ (Fin.natAdd S₀ᶜ.card b)))) (b' (sortedIdx S₁ᶜ b)) : ℤ)) := by
        intro u_out
        set Lout := List.ofFn (fun a : Fin S₀ᶜ.card => ((0 : Fin 2), (u_out a).1)) ++
            List.ofFn (fun b : Fin S₁ᶜ.card => ((1 : Fin 2), b' (sortedIdx S₁ᶜ b)))
        have hlen_out : Lout.length = p := by simp [Lout, ht]
        unfold wedgeCoeff
        rw [dif_pos hlen_out, ← Matrix.det_transpose, Matrix.det_apply]
        let eqv : Fin p ≃ Fin (S₀ᶜ.card + S₁ᶜ.card) := (Fin.castOrderIso ht.symm).toEquiv
        refine Finset.sum_bij (fun τ _ => eqv.symm.trans (τ.trans eqv))
          (fun _ _ => Finset.mem_univ _)
          (fun τ₁ _ τ₂ _ h => by
            ext x
            have := congrArg (fun φ : Equiv.Perm (Fin (S₀ᶜ.card + S₁ᶜ.card)) => eqv.symm (φ (eqv x))) h
            exact congrArg Fin.val (by simpa using this))
          (fun σ _ => ⟨eqv.trans (σ.trans eqv.symm), Finset.mem_univ _, by ext x; simp⟩)
          ?_
        intro τ _
        have hsign : Equiv.Perm.sign (eqv.symm.trans (τ.trans eqv)) = Equiv.Perm.sign τ := by
          have hconj : eqv.symm.trans (τ.trans eqv) = Equiv.permCongr eqv τ := by ext x; rfl
          rw [hconj, Equiv.Perm.sign_permCongr]
        rw [hsign, Units.smul_def, zsmul_eq_mul, mul_assoc]
        congr 1
        simp only [Matrix.transpose_apply, Matrix.of_apply]
        rw [← Equiv.prod_comp eqv.symm, Fin.prod_univ_add]
        congr 1
        · apply Finset.prod_congr rfl; intro a _
          have hget : Lout[(eqv.symm (Fin.castAdd S₁ᶜ.card a)).1]'(by rw [hlen_out]; exact (eqv.symm _).2) =
              ((0 : Fin 2), (u_out a).1) := by
            simp [Lout, eqv]
          rw [hget]
          have hc_eq : τ (eqv.symm (Fin.castAdd S₁ᶜ.card a)) =
              Fin.cast ht ((eqv.symm.trans (τ.trans eqv)) (Fin.castAdd S₁ᶜ.card a)) := by
            apply Fin.ext; simp [eqv]
          rw [hc_eq]
          change (Nat.choose (a' (Fin.cast ht ((eqv.symm.trans (τ.trans eqv)) (Fin.castAdd S₁ᶜ.card a)))) (u_out a).1 : ℤ) *
              (0 : ℤ) ^ (a' (Fin.cast ht ((eqv.symm.trans (τ.trans eqv)) (Fin.castAdd S₁ᶜ.card a))) - (u_out a).1) = _
          set av := a' (Fin.cast ht ((eqv.symm.trans (τ.trans eqv)) (Fin.castAdd S₁ᶜ.card a)))
          by_cases heq : av = (u_out a).1
          · rw [heq, if_pos rfl, Nat.choose_self, Nat.sub_self]; simp
          · rw [if_neg heq]
            rcases lt_or_gt_of_ne heq with hlt | hgt
            · rw [Nat.choose_eq_zero_of_lt hlt]; simp
            · rw [zero_pow (by omega), mul_zero]
        · apply Finset.prod_congr rfl; intro b _
          have hget : Lout[(eqv.symm (Fin.natAdd S₀ᶜ.card b)).1]'(by rw [hlen_out]; exact (eqv.symm _).2) =
              ((1 : Fin 2), b' (sortedIdx S₁ᶜ b)) := by
            simp [Lout, eqv]
          rw [hget]
          have hc_eq : τ (eqv.symm (Fin.natAdd S₀ᶜ.card b)) =
              Fin.cast ht ((eqv.symm.trans (τ.trans eqv)) (Fin.natAdd S₀ᶜ.card b)) := by
            apply Fin.ext; simp [eqv]
          rw [hc_eq]
          change (Nat.choose (a' (Fin.cast ht ((eqv.symm.trans (τ.trans eqv)) (Fin.natAdd S₀ᶜ.card b))))
              (b' (sortedIdx S₁ᶜ b)) : ℤ) * (1 : ℤ) ^ _ = _
          rw [one_pow, mul_one]
      simp_rw [hwc, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro τ _
      have hrearr :
          (∑ u_out : Fin S₀ᶜ.card → Fin M_u,
            (∏ a : Fin S₀ᶜ.card, f (sortedIdx S₀ᶜ a) (u_out a).1) *
              ((Equiv.Perm.sign τ : ℤ) *
                (∏ a : Fin S₀ᶜ.card,
                  if a' (Fin.cast ht (τ (Fin.castAdd S₁ᶜ.card a))) = (u_out a).1 then (1 : ℤ) else 0) *
                (∏ b : Fin S₁ᶜ.card,
                  (Nat.choose (a' (Fin.cast ht (τ (Fin.natAdd S₀ᶜ.card b)))) (b' (sortedIdx S₁ᶜ b)) : ℤ)))) =
          (Equiv.Perm.sign τ : ℤ) *
            (∑ u_out : Fin S₀ᶜ.card → Fin M_u,
              ∏ a : Fin S₀ᶜ.card,
                f (sortedIdx S₀ᶜ a) (u_out a).1 *
                  (if a' (Fin.cast ht (τ (Fin.castAdd S₁ᶜ.card a))) = (u_out a).1 then (1 : ℤ) else 0)) *
            (∏ b : Fin S₁ᶜ.card,
              (Nat.choose (a' (Fin.cast ht (τ (Fin.natAdd S₀ᶜ.card b)))) (b' (sortedIdx S₁ᶜ b)) : ℤ)) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro u_out _
        calc (∏ a : Fin S₀ᶜ.card, f (sortedIdx S₀ᶜ a) (u_out a).1) *
              ((Equiv.Perm.sign τ : ℤ) *
                (∏ a : Fin S₀ᶜ.card,
                  if a' (Fin.cast ht (τ (Fin.castAdd S₁ᶜ.card a))) = (u_out a).1 then (1 : ℤ) else 0) *
                (∏ b : Fin S₁ᶜ.card,
                  (Nat.choose (a' (Fin.cast ht (τ (Fin.natAdd S₀ᶜ.card b)))) (b' (sortedIdx S₁ᶜ b)) : ℤ)))
            = (Equiv.Perm.sign τ : ℤ) *
                ((∏ a : Fin S₀ᶜ.card, f (sortedIdx S₀ᶜ a) (u_out a).1) *
                 (∏ a : Fin S₀ᶜ.card,
                   if a' (Fin.cast ht (τ (Fin.castAdd S₁ᶜ.card a))) = (u_out a).1 then (1 : ℤ) else 0)) *
                (∏ b : Fin S₁ᶜ.card,
                  (Nat.choose (a' (Fin.cast ht (τ (Fin.natAdd S₀ᶜ.card b)))) (b' (sortedIdx S₁ᶜ b)) : ℤ)) := by ring
          _ = _ := by rw [← Finset.prod_mul_distrib]
      rw [hrearr]
      congr 2
      rw [← Fintype.prod_sum (f := fun a (u : Fin M_u) =>
        f (sortedIdx S₀ᶜ a) u.1 *
          (if a' (Fin.cast ht (τ (Fin.castAdd S₁ᶜ.card a))) = u.1 then (1 : ℤ) else 0))]
      apply Finset.prod_congr rfl; intro a _
      set av := a' (Fin.cast ht (τ (Fin.castAdd S₁ᶜ.card a)))
      by_cases hlt : av < M_u
      · rw [Finset.sum_eq_single (⟨av, hlt⟩ : Fin M_u)]
        · simp [av, a']
        · intro u _ hne
          have hne' : av ≠ u.1 := fun h => hne (Fin.ext h.symm)
          rw [if_neg hne', mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hzero : ∑ u : Fin M_u, f (sortedIdx S₀ᶜ a) u.1 * (if av = u.1 then (1 : ℤ) else 0) = 0 := by
          apply Finset.sum_eq_zero; intro u _
          have hne : av ≠ u.1 := by omega
          rw [if_neg hne, mul_zero]
        rw [hzero, hf_supp (sortedIdx S₀ᶜ a) av (lt_of_lt_of_le (hMu (sortedIdx S₀ᶜ a)) (le_of_not_gt hlt))]
    · rw [dif_neg ht]
      apply Finset.sum_eq_zero; intro u_out _
      unfold wedgeCoeff
      rw [dif_neg (by simp [p, ht]), mul_zero]

/-! ### Section 4c: Strict-partition monotonicity, energy bounds, and two-point surjectivity over `ℤ` -/

private lemma strictPart_zero_eq_empty (S : StrictPart 0) : S.1 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  have hle : 2 * x + 1 ≤ ∑ y ∈ S.1, (2 * y + 1) :=
    Finset.single_le_sum (f := fun y => 2 * y + 1) (fun _ _ => Nat.zero_le _) hx
  rw [S.2] at hle
  omega

private lemma strictPart_zero_eq (S₁ S₂ : StrictPart 0) : S₁ = S₂ :=
  Subtype.ext ((strictPart_zero_eq_empty S₁).trans (strictPart_zero_eq_empty S₂).symm)

private lemma strictMono_sorted_strictPart {n : ℕ} (S : StrictPart n) :
    StrictMono (fun i : Fin S.1.card => (S.1.sort (· ≤ ·))[i.1]'(by rw [Finset.length_sort]; exact i.2)) := by
  intro i j hlt
  have hpw := Finset.pairwise_sort S.1 (· ≤ ·)
  have hle := List.pairwise_iff_getElem.mp hpw i.1 j.1 (by rw [Finset.length_sort]; exact i.2)
    (by rw [Finset.length_sort]; exact j.2) hlt
  have hnd := Finset.sort_nodup S.1 (· ≤ ·)
  have hne : (S.1.sort (· ≤ ·))[i.1]'(by rw [Finset.length_sort]; exact i.2) ≠
      (S.1.sort (· ≤ ·))[j.1]'(by rw [Finset.length_sort]; exact j.2) := by
    intro heq
    have hinj := List.nodup_iff_injective_getElem.mp hnd
    have hidx := Fin.mk.inj (hinj (a₁ := ⟨i.1, by rw [Finset.length_sort]; exact i.2⟩)
      (a₂ := ⟨j.1, by rw [Finset.length_sort]; exact j.2⟩) heq)
    exact ne_of_lt hlt (Fin.ext hidx)
  exact lt_of_le_of_ne hle hne

private lemma sortedIdx_congr {n : ℕ} {S T : Finset (Fin n)} (h : S = T) (i : Fin S.card) :
    sortedIdx S i = sortedIdx T (Fin.cast (by rw [h]) i) := by
  subst h; rfl

private lemma strictMono_fin_ge {c : ℕ} {τ : Fin c → Fin c} (hτ : StrictMono τ) :
    ∀ i : Fin c, i.1 ≤ (τ i).1 := by
  rintro ⟨k, hk⟩
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hlt : (⟨k, by omega⟩ : Fin c) < ⟨k + 1, hk⟩ := Fin.mk_lt_mk.mpr (Nat.lt_succ_self k)
    have h1 : k ≤ (τ ⟨k, by omega⟩).1 := ih (by omega)
    have h2 : (τ ⟨k, by omega⟩).1 < (τ ⟨k + 1, hk⟩).1 := hτ hlt
    dsimp only
    omega

private lemma strictMono_perm_eq_one {c : ℕ} {u v : Fin c → ℕ}
    (hu : StrictMono u) (hv : StrictMono v) (σ : Equiv.Perm (Fin c))
    (heq : ∀ i : Fin c, u i = v (σ i)) :
    σ = 1 ∧ u = v := by
  have hσ : StrictMono σ := by
    intro i j hlt
    exact hv.lt_iff_lt.mp (by rw [← heq i, ← heq j]; exact hu hlt)
  have hσ_inv : StrictMono σ.symm := by
    intro i j hlt
    by_contra hnot
    have hle : σ.symm j ≤ σ.symm i := le_of_not_gt hnot
    have hge : j ≤ i := by
      have := hσ.monotone hle
      simpa using this
    exact not_lt_of_ge hge hlt
  have h1 : σ = 1 := by
    ext i
    have ha := strictMono_fin_ge hσ i
    have hb := strictMono_fin_ge hσ_inv (σ i)
    simp only [Equiv.symm_apply_apply] at hb
    simp only [Equiv.Perm.coe_one, id_eq]
    omega
  refine ⟨h1, funext fun i => ?_⟩
  simpa [h1] using heq i

private lemma strictPart_eq_of_sort_eq {n : ℕ} {S₁ S₂ : StrictPart n}
    (hc : S₁.1.card = S₂.1.card)
    (hsort : ∀ i : Fin S₁.1.card,
      (S₁.1.sort (· ≤ ·))[i.1]'(by rw [Finset.length_sort]; exact i.2) =
      (S₂.1.sort (· ≤ ·))[i.1]'(by rw [Finset.length_sort, ← hc]; exact i.2)) :
    S₁ = S₂ := by
  apply Subtype.ext
  ext x
  constructor
  · intro hx
    rcases List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hx) with ⟨idx, hidx, rfl⟩
    have hi : idx < S₁.1.card := by rwa [Finset.length_sort] at hidx
    rw [hsort ⟨idx, hi⟩]
    exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
  · intro hx
    rcases List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hx) with ⟨idx, hidx, rfl⟩
    have hi : idx < S₁.1.card := by rw [hc, ← Finset.length_sort (r := (· ≤ ·))]; exact hidx
    rw [← hsort ⟨idx, hi⟩]
    exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)

private lemma sum_strictPart_sort {n : ℕ} (S : StrictPart n) :
    ∑ i : Fin S.1.card, (2 * (S.1.sort (· ≤ ·))[i.1]'(by rw [Finset.length_sort]; exact i.2) + 1) = n := by
  refine Eq.trans ?_ S.2
  refine Finset.sum_bij (fun i _ => (S.1.sort (· ≤ ·))[i.1]'(by rw [Finset.length_sort]; exact i.2))
    (fun i _ => (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))
    (fun i _ j _ h => (strictMono_sorted_strictPart S).injective h)
    (fun x hx => by
      rcases List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hx) with ⟨idx, hidx, rfl⟩
      exact ⟨⟨idx, by rwa [Finset.length_sort] at hidx⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ => rfl)

private lemma strictPart_card_sq_le {n : ℕ} (S : StrictPart n) : S.1.card ^ 2 ≤ n := by
  have hge : ∀ i : Fin S.1.card, i.1 ≤ (S.1.sort (· ≤ ·))[i.1]'(by rw [Finset.length_sort]; exact i.2) := by
    rintro ⟨k, hk⟩
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have h1 : k ≤ (S.1.sort (· ≤ ·))[k]'(by rw [Finset.length_sort]; omega) := ih (by omega)
      have h2 := strictMono_sorted_strictPart S (show (⟨k, by omega⟩ : Fin S.1.card) < ⟨k + 1, hk⟩ from
        Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
      dsimp only at h2 ⊢
      omega
  have hodd : ∀ m : ℕ, ∑ i : Fin m, (2 * i.1 + 1) = m ^ 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      ring
  calc S.1.card ^ 2
      = ∑ i : Fin S.1.card, (2 * i.1 + 1) := (hodd S.1.card).symm
    _ ≤ ∑ i : Fin S.1.card, (2 * (S.1.sort (· ≤ ·))[i.1]'(by rw [Finset.length_sort]; exact i.2) + 1) :=
        Finset.sum_le_sum fun i _ => by have := hge i; omega
    _ = n := sum_strictPart_sort S

private lemma strictPart_card_le_sqrt {n : ℕ} (S : StrictPart n) : S.1.card ≤ Nat.sqrt n :=
  Nat.le_sqrt.mpr (by simpa [sq] using strictPart_card_sq_le S)

private lemma sum_strictPart_weight {n : ℕ} (hn : 0 < n) (S : StrictPart n) :
    ∑ i : Fin S.1.card,
      (((S.1.sort (· ≤ ·))[i.1]'(by rw [Finset.length_sort]; exact i.2) : ℝ) + 1 / 2) /
        Real.sqrt ((n : ℝ) / 2) =
    Real.sqrt ((n : ℝ) / 2) := by
  have hdiv : ∀ (g : Fin S.1.card → ℝ) (c : ℝ), (∑ i : Fin S.1.card, g i / c) = (∑ i : Fin S.1.card, g i) / c :=
    fun g c => by simp only [div_eq_mul_inv, Finset.sum_mul]
  rw [hdiv]
  have hnum : (∑ i : Fin S.1.card,
      (((S.1.sort (· ≤ ·))[i.1]'(by rw [Finset.length_sort]; exact i.2) : ℝ) + 1 / 2)) = (n : ℝ) / 2 := by
    have hnat : (∑ i : Fin S.1.card,
        (2 * (S.1.sort (· ≤ ·))[i.1]'(by rw [Finset.length_sort]; exact i.2) + 1) : ℝ) = (n : ℝ) := by
      exact_mod_cast sum_strictPart_sort S
    have h2 : 2 * (∑ i : Fin S.1.card,
        (((S.1.sort (· ≤ ·))[i.1]'(by rw [Finset.length_sort]; exact i.2) : ℝ) + 1 / 2)) = (n : ℝ) := by
      rw [Finset.mul_sum, ← hnat]
      apply Finset.sum_congr rfl; intro i _; ring
    linarith only [h2]
  rw [hnum]
  have hpos : (0 : ℝ) < (n : ℝ) / 2 := by positivity
  have hsq : Real.sqrt ((n : ℝ) / 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  rw [div_eq_iff hsq]
  exact (Real.mul_self_sqrt (le_of_lt hpos)).symm

private lemma subsetInv_empty (n : ℕ) : subsetInv (∅ : Finset (Fin n)) = 0 := by
  simp [subsetInv]

private lemma subsetInv_univ (n : ℕ) : subsetInv (Finset.univ : Finset (Fin n)) = 0 := by
  simp [subsetInv]

/-- Case 1 of Lemma 5.1(2): `g = 0`. -/
private lemma twoPtFusion_surjective_g_zero (e : ℕ) (A : StrictPart e) (B : StrictPart 0) :
    let M : ℕ := e + 0 + Nat.sqrt (4 * e * 0) + Nat.sqrt e + Nat.sqrt 0
    ∃ c : ∀ h : Fin (M + 1), StrictPart h.1 → ℤ,
      ∀ (A' : StrictPart e) (B' : StrictPart 0),
        ∑ h : Fin (M + 1), ∑ H : StrictPart h.1,
          c h H * twoPtFusionDef e 0 h.1 H B' A' =
            if A' = A ∧ B' = B then (1 : ℤ) else 0 := by
  dsimp only
  set M : ℕ := e + 0 + Nat.sqrt (4 * e * 0) + Nat.sqrt e + Nat.sqrt 0
  set p₀ := A.1.card
  set a : Fin p₀ → ℕ := fun k => (A.1.sort (· ≤ ·))[k.1]'(by rw [Finset.length_sort]; exact k.2)
  let f : Fin p₀ → ℕ → ℤ := fun k u => testForm (a k) 0 u
  let maxU : Fin p₀ → ℕ := fun k => a k
  have hf_supp : ∀ k u, maxU k < u → f k u = 0 := fun k u hlt => testForm_eq_zero_of_gt (by simpa [maxU] using hlt)
  have hsum_maxU : ∑ k : Fin p₀, (2 * maxU k + 1) = e := sum_strictPart_sort A
  have hMh : ∑ k : Fin p₀, (2 * maxU k + 1) ≤ M := by rw [hsum_maxU]; omega
  have hMu : ∀ k : Fin p₀, maxU k < e + 1 := by
    intro k
    have hle : 2 * maxU k + 1 ≤ e := by
      rw [← hsum_maxU]
      exact Finset.single_le_sum (f := fun i => 2 * maxU i + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    omega
  refine ⟨fun h H => wedgeExpandCoeff f H, fun A' B' => ?_⟩
  rw [twoPtFusion_wedge_expand f maxU hf_supp hMu hMh B' A']
  have hB'_eq : B' = B := strictPart_zero_eq B' B
  have hq0 : B'.1.card = 0 := by rw [strictPart_zero_eq_empty B']; rfl
  -- Only `S₀ = ∅` and `S₁ = ∅` survive!
  rw [Finset.sum_eq_single (∅ : Finset (Fin p₀))]
  · rw [Finset.sum_eq_single (∅ : Finset (Fin B'.1.card))]
    · have hcard0 : (∅ : Finset (Fin p₀)).card = (∅ : Finset (Fin B'.1.card)).card := by simp
      rw [dif_pos hcard0]
      have hsign0 : (-1 : ℤ) ^ (subsetInv (∅ : Finset (Fin p₀)) + subsetInv (∅ : Finset (Fin B'.1.card)) +
          (∅ : Finset (Fin B'.1.card)).card * (∅ : Finset (Fin p₀))ᶜ.card) = 1 := by
        simp [subsetInv_empty]
      have hpf0 : (-1 : ℤ) ^ ((∅ : Finset (Fin p₀)).card * ((∅ : Finset (Fin p₀)).card - 1) / 2) *
          ∑ β : Equiv.Perm (Fin (∅ : Finset (Fin p₀)).card), (Equiv.Perm.sign β : ℤ) *
            ∏ x : Fin (∅ : Finset (Fin p₀)).card,
              ∑ u : Fin (e + 1), f (sortedIdx ∅ x) u.1 *
                twoPtKernelZ u.1 ((B'.1.sort (· ≤ ·))[(sortedIdx ∅ (Fin.cast hcard0 (β x))).1]'(by
                  rw [Finset.length_sort]; exact (sortedIdx ∅ _).2)) = 1 := by
        have hperm_uniq : ∀ β : Equiv.Perm (Fin (∅ : Finset (Fin p₀)).card), β = 1 := by
          intro β; ext x; exact absurd x.2 (by simp)
        rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin (∅ : Finset (Fin p₀)).card))]
        · have hp1 : (∏ x : Fin (∅ : Finset (Fin p₀)).card,
              ∑ u : Fin (e + 1), f (sortedIdx ∅ x) u.1 *
                twoPtKernelZ u.1 ((B'.1.sort (· ≤ ·))[(sortedIdx ∅ (Fin.cast hcard0
                  ((1 : Equiv.Perm (Fin (∅ : Finset (Fin p₀)).card)) x))).1]'(by
                    rw [Finset.length_sort]; exact (sortedIdx ∅ _).2))) = 1 :=
            Finset.prod_eq_one fun x _ => absurd x.2 (by simp)
          rw [hp1, Equiv.Perm.sign_one]; simp
        · intro β _ hne; exact absurd (hperm_uniq β) hne
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsign0, hpf0, one_mul, one_mul]
      have hc_s0 : (∅ : Finset (Fin p₀))ᶜ.card = p₀ := by simp
      have hc_s1 : (∅ : Finset (Fin B'.1.card))ᶜ.card = 0 := by simp [hq0]
      set a' : Fin A'.1.card → ℕ := fun c => (A'.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort]; exact c.2)
      by_cases ht : (∅ : Finset (Fin p₀))ᶜ.card + (∅ : Finset (Fin B'.1.card))ᶜ.card = A'.1.card
      · rw [dif_pos ht]
        have hp_eq : p₀ = A'.1.card := by omega
        have hterm_eq : ∀ τ : Equiv.Perm (Fin ((∅ : Finset (Fin p₀))ᶜ.card + (∅ : Finset (Fin B'.1.card))ᶜ.card)),
            (Equiv.Perm.sign τ : ℤ) *
              (∏ x : Fin (∅ : Finset (Fin p₀))ᶜ.card,
                f (sortedIdx (∅ : Finset (Fin p₀))ᶜ x)
                  (a' (Fin.cast ht (τ (Fin.castAdd (∅ : Finset (Fin B'.1.card))ᶜ.card x))))) *
              (∏ y : Fin (∅ : Finset (Fin B'.1.card))ᶜ.card,
                (Nat.choose (a' (Fin.cast ht (τ (Fin.natAdd (∅ : Finset (Fin p₀))ᶜ.card y))))
                  ((B'.1.sort (· ≤ ·))[(sortedIdx (∅ : Finset (Fin B'.1.card))ᶜ y).1]'(by
                    rw [Finset.length_sort]; exact (sortedIdx _ _).2)) : ℤ)) =
            if ∀ x : Fin (∅ : Finset (Fin p₀))ᶜ.card,
                a (sortedIdx (∅ : Finset (Fin p₀))ᶜ x) =
                a' (Fin.cast ht (τ (Fin.castAdd (∅ : Finset (Fin B'.1.card))ᶜ.card x)))
            then (Equiv.Perm.sign τ : ℤ) else 0 := by
          intro τ
          have hprod1 : (∏ y : Fin (∅ : Finset (Fin B'.1.card))ᶜ.card,
              (Nat.choose (a' (Fin.cast ht (τ (Fin.natAdd (∅ : Finset (Fin p₀))ᶜ.card y))))
                ((B'.1.sort (· ≤ ·))[(sortedIdx (∅ : Finset (Fin B'.1.card))ᶜ y).1]'(by
                  rw [Finset.length_sort]; exact (sortedIdx _ _).2)) : ℤ)) = 1 := by
            apply Finset.prod_eq_one; intro y _; exact absurd y.2 (by omega)
          rw [hprod1, mul_one]
          by_cases hall : ∀ x : Fin (∅ : Finset (Fin p₀))ᶜ.card,
              a (sortedIdx (∅ : Finset (Fin p₀))ᶜ x) =
              a' (Fin.cast ht (τ (Fin.castAdd (∅ : Finset (Fin B'.1.card))ᶜ.card x)))
          · rw [if_pos hall]
            have hp1 : (∏ x : Fin (∅ : Finset (Fin p₀))ᶜ.card,
                f (sortedIdx (∅ : Finset (Fin p₀))ᶜ x)
                  (a' (Fin.cast ht (τ (Fin.castAdd (∅ : Finset (Fin B'.1.card))ᶜ.card x))))) = 1 := by
              apply Finset.prod_eq_one; intro x _
              rw [← hall x]; exact testForm_self _ 0
            rw [hp1, mul_one]
          · rw [if_neg hall]
            push Not at hall
            rcases hall with ⟨x₀, hne⟩
            have hf0 : f (sortedIdx (∅ : Finset (Fin p₀))ᶜ x₀)
                (a' (Fin.cast ht (τ (Fin.castAdd (∅ : Finset (Fin B'.1.card))ᶜ.card x₀)))) = 0 := by
              unfold f testForm; rw [if_neg (by omega)]
            rw [Finset.prod_eq_zero (Finset.mem_univ x₀) hf0, mul_zero]
        rw [Finset.sum_congr rfl fun τ _ => hterm_eq τ]
        have hidx_eq : ∀ x : Fin (∅ : Finset (Fin p₀))ᶜ.card, (sortedIdx (∅ : Finset (Fin p₀))ᶜ x).1 = x.1 := by
          intro x
          have hce : (∅ : Finset (Fin p₀))ᶜ = Finset.univ := Finset.compl_empty
          generalize hU : (∅ : Finset (Fin p₀))ᶜ = U at x hce ⊢
          subst hce
          exact sortedIdx_univ p₀ x
        by_cases hA' : A' = A
        · subst hA'
          rw [if_pos ⟨rfl, hB'_eq⟩]
          rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin ((∅ : Finset (Fin p₀))ᶜ.card + (∅ : Finset (Fin B'.1.card))ᶜ.card)))]
          · rw [if_pos]
            · simp
            · intro x
              congr 1; apply Fin.ext; simp [hidx_eq x]
          · intro τ _ hne
            rw [if_neg]
            intro hall
            apply hne
            -- `τ` induces a permutation of `Fin p₀` fixing `a`, hence `τ = 1`
            let eT : Fin p₀ ≃ Fin ((∅ : Finset (Fin p₀))ᶜ.card + (∅ : Finset (Fin B'.1.card))ᶜ.card) :=
              (Fin.castOrderIso (by omega)).toEquiv
            let σ : Equiv.Perm (Fin p₀) := eT.trans (τ.trans eT.symm)
            have hσ_eq : ∀ k : Fin p₀, a k = a (σ k) := by
              intro k
              let x : Fin (∅ : Finset (Fin p₀))ᶜ.card := ⟨k.1, by omega⟩
              have hx := hall x
              have h1 : sortedIdx (∅ : Finset (Fin p₀))ᶜ x = k := Fin.ext (by simp [x, hidx_eq x])
              have h2 : Fin.cast ht (τ (Fin.castAdd (∅ : Finset (Fin B'.1.card))ᶜ.card x)) = σ k := by
                apply Fin.ext
                have harg : Fin.castAdd (∅ : Finset (Fin B'.1.card))ᶜ.card x = eT k := Fin.ext (by simp [x, eT])
                rw [harg]; simp [σ, eT]
              rw [h1, h2] at hx
              exact hx
            have hσ1 := (strictMono_perm_eq_one (strictMono_sorted_strictPart A')
              (strictMono_sorted_strictPart A') σ hσ_eq).1
            ext y
            have hy := congrArg (fun p : Equiv.Perm (Fin p₀) => (p (eT.symm y)).1) hσ1
            simpa [σ, eT] using hy
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [if_neg (fun h => hA' h.1)]
          apply Finset.sum_eq_zero; intro τ _
          rw [if_neg]
          intro hall
          apply hA'
          let eT : Fin p₀ ≃ Fin ((∅ : Finset (Fin p₀))ᶜ.card + (∅ : Finset (Fin B'.1.card))ᶜ.card) :=
            (Fin.castOrderIso (by omega)).toEquiv
          let eA' : Fin p₀ ≃ Fin A'.1.card := (Fin.castOrderIso hp_eq).toEquiv
          let σ : Equiv.Perm (Fin p₀) := eT.trans (τ.trans eT.symm)
          have hσ_eq : ∀ k : Fin p₀, a k = (a' ∘ eA') (σ k) := by
            intro k
            let x : Fin (∅ : Finset (Fin p₀))ᶜ.card := ⟨k.1, by omega⟩
            have hx := hall x
            have h1 : sortedIdx (∅ : Finset (Fin p₀))ᶜ x = k := Fin.ext (by simp [x, hidx_eq x])
            have h2 : Fin.cast ht (τ (Fin.castAdd (∅ : Finset (Fin B'.1.card))ᶜ.card x)) = eA' (σ k) := by
              apply Fin.ext
              have harg : Fin.castAdd (∅ : Finset (Fin B'.1.card))ᶜ.card x = eT k := Fin.ext (by simp [x, eT])
              rw [harg]; simp [σ, eT, eA']
            rw [h1, h2] at hx
            exact hx
          have hv_mono : StrictMono (a' ∘ eA') := fun i j hlt =>
            strictMono_sorted_strictPart A' (Fin.mk_lt_mk.mpr (by simpa [eA'] using hlt))
          have hu_eq := (strictMono_perm_eq_one (strictMono_sorted_strictPart A) hv_mono σ hσ_eq).2
          exact (strictPart_eq_of_sort_eq hp_eq (fun k => by
            have := congrFun hu_eq k; simpa [a, a', eA'] using this)).symm
      · rw [dif_neg ht, if_neg]
        intro ⟨hA', _⟩; subst hA'; exact ht (by omega)
    · intro S₁ _ hne
      exfalso; apply hne; ext x; exact absurd x.2 (by omega)
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro S₀ _ hne
    apply Finset.sum_eq_zero; intro S₁ _
    have hS1_card : S₁.card = 0 := by
      rw [Finset.card_eq_zero]; ext x; exact absurd x.2 (by omega)
    have hS0_pos : 0 < S₀.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    rw [dif_neg (by omega), mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Case 2 of Lemma 5.1(2): `e = 0 < g`. -/
private lemma twoPtFusion_surjective_e_zero (g : ℕ) (A : StrictPart 0) (B : StrictPart g) :
    let M : ℕ := 0 + g + Nat.sqrt (4 * 0 * g) + Nat.sqrt 0 + Nat.sqrt g
    ∃ c : ∀ h : Fin (M + 1), StrictPart h.1 → ℤ,
      ∀ (A' : StrictPart 0) (B' : StrictPart g),
        ∑ h : Fin (M + 1), ∑ H : StrictPart h.1,
          c h H * twoPtFusionDef 0 g h.1 H B' A' =
            if A' = A ∧ B' = B then (1 : ℤ) else 0 := by
  dsimp only
  set M : ℕ := 0 + g + Nat.sqrt (4 * 0 * g) + Nat.sqrt 0 + Nat.sqrt g
  set q₀ := B.1.card
  set b : Fin q₀ → ℕ := fun k => (B.1.sort (· ≤ ·))[k.1]'(by rw [Finset.length_sort]; exact k.2)
  let f : Fin q₀ → ℕ → ℤ := fun k u => testForm 0 (b k) u
  let maxU : Fin q₀ → ℕ := fun k => b k
  have hf_supp : ∀ k u, maxU k < u → f k u = 0 := fun k u hlt => testForm_eq_zero_of_gt (by simpa [maxU] using hlt)
  have hsum_maxU : ∑ k : Fin q₀, (2 * maxU k + 1) = g := sum_strictPart_sort B
  have hMh : ∑ k : Fin q₀, (2 * maxU k + 1) ≤ M := by rw [hsum_maxU]; omega
  have hMu : ∀ k : Fin q₀, maxU k < g + 1 := by
    intro k
    have hle : 2 * maxU k + 1 ≤ g := by
      rw [← hsum_maxU]
      exact Finset.single_le_sum (f := fun i => 2 * maxU i + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    omega
  let ε : ℤ := (-1 : ℤ) ^ (q₀ * (q₀ - 1) / 2) * (-1 : ℤ) ^ q₀
  have hε_sq : ε * ε = 1 := by
    simp only [ε]
    calc ((-1 : ℤ) ^ (q₀ * (q₀ - 1) / 2) * (-1 : ℤ) ^ q₀) *
          ((-1 : ℤ) ^ (q₀ * (q₀ - 1) / 2) * (-1 : ℤ) ^ q₀)
        = ((-1 : ℤ) ^ (q₀ * (q₀ - 1) / 2)) ^ 2 * ((-1 : ℤ) ^ q₀) ^ 2 := by ring
      _ = 1 := by rw [← pow_mul, ← pow_mul, mul_comm _ 2, mul_comm q₀ 2, pow_mul, pow_mul]; norm_num
  refine ⟨fun h H => ε * wedgeExpandCoeff f H, fun A' B' => ?_⟩
  have hpull_ε :
      (∑ h : Fin (M + 1), ∑ H : StrictPart h.1, ε * wedgeExpandCoeff f H * twoPtFusionDef 0 g h.1 H B' A') =
      ε * ∑ h : Fin (M + 1), ∑ H : StrictPart h.1, wedgeExpandCoeff f H * twoPtFusionDef 0 g h.1 H B' A' := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro h _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro H _; ring
  rw [hpull_ε, twoPtFusion_wedge_expand f maxU hf_supp hMu hMh B' A']
  have hA'_eq : A' = A := strictPart_zero_eq A' A
  have hp0 : A'.1.card = 0 := by rw [strictPart_zero_eq_empty A']; rfl
  -- Only `S₀ = univ` and `S₁ = univ` survive (since `S₀ᶜ.card + S₁ᶜ.card = 0`)
  have hinner_sum :
      (∑ S₀ : Finset (Fin q₀), ∑ S₁ : Finset (Fin B'.1.card),
        (-1 : ℤ) ^ (subsetInv S₀ + subsetInv S₁ + S₁.card * S₀ᶜ.card) *
        (if hr : S₀.card = S₁.card then
          (-1 : ℤ) ^ (S₀.card * (S₀.card - 1) / 2) *
            ∑ β : Equiv.Perm (Fin S₀.card), (Equiv.Perm.sign β : ℤ) *
              ∏ x : Fin S₀.card,
                ∑ u : Fin (g + 1), f (sortedIdx S₀ x) u.1 *
                  twoPtKernelZ u.1 ((B'.1.sort (· ≤ ·))[(sortedIdx S₁ (Fin.cast hr (β x))).1]'(by
                    rw [Finset.length_sort]; exact (sortedIdx S₁ _).2))
         else 0) *
        (if ht : S₀ᶜ.card + S₁ᶜ.card = A'.1.card then
          ∑ τ : Equiv.Perm (Fin (S₀ᶜ.card + S₁ᶜ.card)), (Equiv.Perm.sign τ : ℤ) *
            (∏ x : Fin S₀ᶜ.card,
              f (sortedIdx S₀ᶜ x) ((A'.1.sort (· ≤ ·))[(Fin.cast ht (τ (Fin.castAdd S₁ᶜ.card x))).1]'(by
                rw [Finset.length_sort]; exact (Fin.cast ht _).2))) *
            (∏ y : Fin S₁ᶜ.card,
              (Nat.choose ((A'.1.sort (· ≤ ·))[(Fin.cast ht (τ (Fin.natAdd S₀ᶜ.card y))).1]'(by
                rw [Finset.length_sort]; exact (Fin.cast ht _).2))
                ((B'.1.sort (· ≤ ·))[(sortedIdx S₁ᶜ y).1]'(by rw [Finset.length_sort]; exact (sortedIdx S₁ᶜ y).2)) : ℤ))
         else 0)) =
      if B' = B then ε else 0 := by
    rw [Finset.sum_eq_single (Finset.univ : Finset (Fin q₀))]
    · rw [Finset.sum_eq_single (Finset.univ : Finset (Fin B'.1.card))]
      · have hsign0 : (-1 : ℤ) ^ (subsetInv (Finset.univ : Finset (Fin q₀)) +
            subsetInv (Finset.univ : Finset (Fin B'.1.card)) +
            (Finset.univ : Finset (Fin B'.1.card)).card * (Finset.univ : Finset (Fin q₀))ᶜ.card) = 1 := by
          simp [subsetInv_univ]
        have ht0 : (Finset.univ : Finset (Fin q₀))ᶜ.card + (Finset.univ : Finset (Fin B'.1.card))ᶜ.card = A'.1.card := by
          simp [hp0]
        have hwc0 :
            (if ht : (Finset.univ : Finset (Fin q₀))ᶜ.card + (Finset.univ : Finset (Fin B'.1.card))ᶜ.card = A'.1.card then
              ∑ τ : Equiv.Perm (Fin ((Finset.univ : Finset (Fin q₀))ᶜ.card + (Finset.univ : Finset (Fin B'.1.card))ᶜ.card)),
                (Equiv.Perm.sign τ : ℤ) *
                (∏ x : Fin (Finset.univ : Finset (Fin q₀))ᶜ.card,
                  f (sortedIdx (Finset.univ : Finset (Fin q₀))ᶜ x)
                    ((A'.1.sort (· ≤ ·))[(Fin.cast ht (τ (Fin.castAdd _ x))).1]'(by rw [Finset.length_sort]; exact (Fin.cast ht _).2))) *
                (∏ y : Fin (Finset.univ : Finset (Fin B'.1.card))ᶜ.card,
                  (Nat.choose ((A'.1.sort (· ≤ ·))[(Fin.cast ht (τ (Fin.natAdd _ y))).1]'(by rw [Finset.length_sort]; exact (Fin.cast ht _).2))
                    ((B'.1.sort (· ≤ ·))[(sortedIdx _ y).1]'(by rw [Finset.length_sort]; exact (sortedIdx _ _).2)) : ℤ))
             else 0) = 1 := by
          rw [dif_pos ht0]
          rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin ((Finset.univ : Finset (Fin q₀))ᶜ.card + (Finset.univ : Finset (Fin B'.1.card))ᶜ.card)))]
          · have hp1 : (∏ x : Fin (Finset.univ : Finset (Fin q₀))ᶜ.card,
                f (sortedIdx (Finset.univ : Finset (Fin q₀))ᶜ x)
                  ((A'.1.sort (· ≤ ·))[(Fin.cast ht0 ((1 : Equiv.Perm (Fin ((Finset.univ : Finset (Fin q₀))ᶜ.card + (Finset.univ : Finset (Fin B'.1.card))ᶜ.card))) (Fin.castAdd _ x))).1]'(by
                    rw [Finset.length_sort]; exact (Fin.cast ht0 _).2))) = 1 :=
              Finset.prod_eq_one fun x _ => absurd x.2 (by simp)
            have hp2 : (∏ y : Fin (Finset.univ : Finset (Fin B'.1.card))ᶜ.card,
                (Nat.choose ((A'.1.sort (· ≤ ·))[(Fin.cast ht0 ((1 : Equiv.Perm (Fin ((Finset.univ : Finset (Fin q₀))ᶜ.card + (Finset.univ : Finset (Fin B'.1.card))ᶜ.card))) (Fin.natAdd _ y))).1]'(by
                    rw [Finset.length_sort]; exact (Fin.cast ht0 _).2))
                  ((B'.1.sort (· ≤ ·))[(sortedIdx _ y).1]'(by rw [Finset.length_sort]; exact (sortedIdx _ _).2)) : ℤ)) = 1 :=
              Finset.prod_eq_one fun y _ => absurd y.2 (by simp)
            rw [hp1, hp2, Equiv.Perm.sign_one]; simp
          · intro τ _ hne; exfalso; apply hne; ext x; exact absurd x.2 (by simp)
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsign0, one_mul, hwc0, mul_one]
        set b' : Fin B'.1.card → ℕ := fun j => (B'.1.sort (· ≤ ·))[j.1]'(by rw [Finset.length_sort]; exact j.2)
        by_cases hr : (Finset.univ : Finset (Fin q₀)).card = (Finset.univ : Finset (Fin B'.1.card)).card
        · rw [dif_pos hr]
          have hq_eq : q₀ = B'.1.card := by simpa using hr
          have hterm : ∀ β : Equiv.Perm (Fin (Finset.univ : Finset (Fin q₀)).card),
              (Equiv.Perm.sign β : ℤ) *
                (∏ x : Fin (Finset.univ : Finset (Fin q₀)).card,
                  ∑ u : Fin (g + 1), f (sortedIdx Finset.univ x) u.1 *
                    twoPtKernelZ u.1 (b' (sortedIdx Finset.univ (Fin.cast hr (β x))))) =
              if ∀ x : Fin (Finset.univ : Finset (Fin q₀)).card,
                  b (sortedIdx Finset.univ x) = b' (sortedIdx Finset.univ (Fin.cast hr (β x)))
              then (Equiv.Perm.sign β : ℤ) * (-1 : ℤ) ^ q₀ else 0 := by
            intro β
            by_cases hall : ∀ x : Fin (Finset.univ : Finset (Fin q₀)).card,
                b (sortedIdx Finset.univ x) = b' (sortedIdx Finset.univ (Fin.cast hr (β x)))
            · rw [if_pos hall]
              have hp1 : (∏ x : Fin (Finset.univ : Finset (Fin q₀)).card,
                  ∑ u : Fin (g + 1), f (sortedIdx Finset.univ x) u.1 *
                    twoPtKernelZ u.1 (b' (sortedIdx Finset.univ (Fin.cast hr (β x))))) = (-1 : ℤ) ^ q₀ := by
                have h1 : ∀ x : Fin (Finset.univ : Finset (Fin q₀)).card,
                    (∑ u : Fin (g + 1), f (sortedIdx Finset.univ x) u.1 *
                      twoPtKernelZ u.1 (b' (sortedIdx Finset.univ (Fin.cast hr (β x))))) = -1 := by
                  intro x
                  rw [← hall x]
                  exact testForm_pairing_self (by simpa [maxU] using hMu (sortedIdx Finset.univ x))
                simp_rw [h1]
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.card_univ, Fintype.card_fin]
              rw [hp1]
            · rw [if_neg hall]
              -- If not all equal, since `∑ b = g = ∑ b'`, some `x` must have `b' < b`, killing the factor!
              have hex : ∃ x : Fin (Finset.univ : Finset (Fin q₀)).card,
                  b' (sortedIdx Finset.univ (Fin.cast hr (β x))) < b (sortedIdx Finset.univ x) := by
                by_contra hno
                push Not at hno
                have hsum_eq :
                    (∑ x : Fin (Finset.univ : Finset (Fin q₀)).card, (2 * b (sortedIdx Finset.univ x) + 1)) =
                    ∑ x : Fin (Finset.univ : Finset (Fin q₀)).card,
                      (2 * b' (sortedIdx Finset.univ (Fin.cast hr (β x))) + 1) := by
                  have hL : (∑ x : Fin (Finset.univ : Finset (Fin q₀)).card, (2 * b (sortedIdx Finset.univ x) + 1)) = g := by
                    refine Eq.trans ?_ (sum_strictPart_sort B)
                    refine Finset.sum_bij (fun x _ => sortedIdx Finset.univ x)
                      (fun _ _ => Finset.mem_univ _)
                      (fun _ _ _ _ h => sortedIdx_injective _ h)
                      (fun k _ => by rcases sortedIdx_surj Finset.univ (Finset.mem_univ k) with ⟨x, rfl⟩; exact ⟨x, Finset.mem_univ _, rfl⟩)
                      (fun _ _ => rfl)
                  have hR : (∑ x : Fin (Finset.univ : Finset (Fin q₀)).card,
                      (2 * b' (sortedIdx Finset.univ (Fin.cast hr (β x))) + 1)) = g := by
                    refine Eq.trans ?_ (sum_strictPart_sort B')
                    refine Finset.sum_bij (fun x _ => sortedIdx Finset.univ (Fin.cast hr (β x)))
                      (fun _ _ => Finset.mem_univ _)
                      (fun x₁ _ x₂ _ h => β.injective (Fin.ext (by
                        have hv := congrArg Fin.val (sortedIdx_injective _ h)
                        exact hv)))
                      (fun j _ => by
                        rcases sortedIdx_surj (Finset.univ : Finset (Fin B'.1.card)) (Finset.mem_univ j) with ⟨y, rfl⟩
                        refine ⟨β.symm (Fin.cast hr.symm y), Finset.mem_univ _, ?_⟩
                        congr 1; apply Fin.ext; rw [Fin.val_cast, Equiv.apply_symm_apply]; rfl)
                      (fun _ _ => rfl)
                  exact hL.trans hR.symm
                have heq_all := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
                  (f := fun x => 2 * b (sortedIdx Finset.univ x) + 1)
                  (g := fun x => 2 * b' (sortedIdx Finset.univ (Fin.cast hr (β x))) + 1)
                  (fun x _ => by have := hno x; omega)).mp hsum_eq
                apply hall; intro x; have := heq_all x (Finset.mem_univ x); omega
              rcases hex with ⟨x₀, hlt⟩
              have hz : (∑ u : Fin (g + 1), f (sortedIdx Finset.univ x₀) u.1 *
                  twoPtKernelZ u.1 (b' (sortedIdx Finset.univ (Fin.cast hr (β x₀))))) = 0 :=
                testForm_pairing_eq_zero_of_lt (by simpa [maxU] using hMu (sortedIdx Finset.univ x₀)) hlt
              rw [Finset.prod_eq_zero (Finset.mem_univ x₀) hz, mul_zero]
          rw [Finset.sum_congr rfl fun β _ => hterm β]
          have hcard_u : (Finset.univ : Finset (Fin q₀)).card = q₀ := by simp
          by_cases hB' : B' = B
          · subst hB'
            rw [if_pos rfl]
            rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin (Finset.univ : Finset (Fin q₀)).card))]
            · have hall1 : ∀ x : Fin (Finset.univ : Finset (Fin q₀)).card,
                  b (sortedIdx Finset.univ x) = b' (sortedIdx Finset.univ (Fin.cast hr ((1 : Equiv.Perm (Fin (Finset.univ : Finset (Fin q₀)).card)) x))) :=
                fun x => rfl
              rw [if_pos hall1, Equiv.Perm.sign_one]
              simp [ε, hcard_u]
            · intro β _ hne
              rw [if_neg]; intro hall; apply hne
              let eQ : Fin q₀ ≃ Fin (Finset.univ : Finset (Fin q₀)).card := (Fin.castOrderIso hcard_u.symm).toEquiv
              let σ : Equiv.Perm (Fin q₀) := eQ.trans (β.trans eQ.symm)
              have hσ_eq : ∀ k : Fin q₀, b k = b (σ k) := by
                intro k
                have hx := hall (eQ k)
                have h1 : sortedIdx Finset.univ (eQ k) = k :=
                  Fin.ext ((sortedIdx_univ q₀ (eQ k)).trans rfl)
                have h2 : sortedIdx Finset.univ (Fin.cast hr (β (eQ k))) = σ k :=
                  Fin.ext ((sortedIdx_univ q₀ (Fin.cast hr (β (eQ k)))).trans rfl)
                rw [h1, h2] at hx; exact hx
              have hσ1 := (strictMono_perm_eq_one (strictMono_sorted_strictPart B')
                (strictMono_sorted_strictPart B') σ hσ_eq).1
              ext y
              have hy := congrArg (fun p : Equiv.Perm (Fin q₀) => (p (eQ.symm y)).1) hσ1
              simp only [σ, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.Perm.coe_one, id_eq] at hy
              exact hy
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [if_neg hB']
            have hsum0 : (∑ β : Equiv.Perm (Fin (Finset.univ : Finset (Fin q₀)).card),
                if ∀ x : Fin (Finset.univ : Finset (Fin q₀)).card,
                    b (sortedIdx Finset.univ x) = b' (sortedIdx Finset.univ (Fin.cast hr (β x)))
                then (Equiv.Perm.sign β : ℤ) * (-1 : ℤ) ^ q₀ else 0) = 0 := by
              apply Finset.sum_eq_zero; intro β _
              rw [if_neg]; intro hall; apply hB'
              let eQ : Fin q₀ ≃ Fin (Finset.univ : Finset (Fin q₀)).card := (Fin.castOrderIso hcard_u.symm).toEquiv
              let eB' : Fin q₀ ≃ Fin B'.1.card := (Fin.castOrderIso hq_eq).toEquiv
              let σ : Equiv.Perm (Fin q₀) := eQ.trans (β.trans eQ.symm)
              have hσ_eq : ∀ k : Fin q₀, b k = (b' ∘ eB') (σ k) := by
                intro k
                have hx := hall (eQ k)
                have h1 : sortedIdx Finset.univ (eQ k) = k :=
                  Fin.ext ((sortedIdx_univ q₀ (eQ k)).trans rfl)
                have h2 : sortedIdx Finset.univ (Fin.cast hr (β (eQ k))) = eB' (σ k) :=
                  Fin.ext ((sortedIdx_univ B'.1.card (Fin.cast hr (β (eQ k)))).trans rfl)
                rw [h1, h2] at hx; exact hx
              have hv_mono : StrictMono (b' ∘ eB') := fun i j hlt =>
                strictMono_sorted_strictPart B' (Fin.mk_lt_mk.mpr (by simpa [eB'] using hlt))
              have hu_eq := (strictMono_perm_eq_one (strictMono_sorted_strictPart B) hv_mono σ hσ_eq).2
              exact (strictPart_eq_of_sort_eq hq_eq (fun k => by
                have := congrFun hu_eq k; simpa [b, b', eB'] using this)).symm
            rw [hsum0, mul_zero]
        · rw [dif_neg hr, if_neg]
          intro hB'; subst hB'; exact hr rfl
      · intro S₁ _ hne
        have hpos : 0 < S₁ᶜ.card := by
          rw [Finset.card_compl, Fintype.card_fin]
          have hlt : S₁.card < (Finset.univ : Finset (Fin B'.1.card)).card :=
            Finset.card_lt_card (lt_of_le_of_ne (Finset.subset_univ S₁) hne)
          simp only [Finset.card_univ, Fintype.card_fin] at hlt
          omega
        rw [dif_neg (show ¬ (Finset.univ : Finset (Fin q₀))ᶜ.card + S₁ᶜ.card = A'.1.card by omega), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro S₀ _ hne
      apply Finset.sum_eq_zero; intro S₁ _
      have hpos : 0 < S₀ᶜ.card := by
        rw [Finset.card_compl, Fintype.card_fin]
        have hlt : S₀.card < (Finset.univ : Finset (Fin q₀)).card :=
          Finset.card_lt_card (lt_of_le_of_ne (Finset.subset_univ S₀) hne)
        simp only [Finset.card_univ, Fintype.card_fin] at hlt
        omega
      rw [dif_neg (show ¬ S₀ᶜ.card + S₁ᶜ.card = A'.1.card by omega), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hinner_sum]
  by_cases hB' : B' = B
  · rw [if_pos hB', if_pos ⟨hA'_eq, hB'⟩, hε_sq]
  · rw [if_neg hB', if_neg (fun h => hB' h.2), mul_zero]

/-- Case 3 of Lemma 5.1(2): `0 < e` and `0 < g`. -/
private lemma twoPtFusion_surjective_pos {e g : ℕ} (he : 0 < e) (hg : 0 < g)
    (A : StrictPart e) (B : StrictPart g) :
    let M : ℕ := e + g + Nat.sqrt (4 * e * g) + Nat.sqrt e + Nat.sqrt g
    ∃ c : ∀ h : Fin (M + 1), StrictPart h.1 → ℤ,
      ∀ (A' : StrictPart e) (B' : StrictPart g),
        ∑ h : Fin (M + 1), ∑ H : StrictPart h.1,
          c h H * twoPtFusionDef e g h.1 H B' A' =
            if A' = A ∧ B' = B then (1 : ℤ) else 0 := by
  dsimp only
  set M : ℕ := e + g + Nat.sqrt (4 * e * g) + Nat.sqrt e + Nat.sqrt g
  set p₀ := A.1.card
  set q₀ := B.1.card
  set m := p₀ + q₀
  set a : Fin p₀ → ℕ := fun i => (A.1.sort (· ≤ ·))[i.1]'(by rw [Finset.length_sort]; exact i.2)
  set b : Fin q₀ → ℕ := fun j => (B.1.sort (· ≤ ·))[j.1]'(by rw [Finset.length_sort]; exact j.2)
  set w : ℝ := Real.sqrt ((e : ℝ) / 2)
  set v : ℝ := Real.sqrt ((g : ℝ) / 2)
  have hw_pos : 0 < w := Real.sqrt_pos.mpr (by positivity)
  have hv_pos : 0 < v := Real.sqrt_pos.mpr (by positivity)
  -- Target weights `ϖ : Fin m → ℝ` and test-form parameters `(cParam, dParam)`
  let ϖ : Fin m → ℝ := fun k =>
    if hk : k.1 < p₀ then ((a ⟨k.1, hk⟩ : ℝ) + 1 / 2) / w
    else ((b ⟨k.1 - p₀, by omega⟩ : ℝ) + 1 / 2) / v
  let cParam : Fin m → ℕ := fun k =>
    if hk : k.1 < p₀ then a ⟨k.1, hk⟩
    else Nat.floor (w * (((b ⟨k.1 - p₀, by omega⟩ : ℝ) + 1 / 2) / v) + 1 / 2)
  let dParam : Fin m → ℕ := fun k =>
    if hk : k.1 < p₀ then Nat.floor (v * (((a ⟨k.1, hk⟩ : ℝ) + 1 / 2) / w) + 1 / 2)
    else b ⟨k.1 - p₀, by omega⟩
  let f : Fin m → ℕ → ℤ := fun k u => testForm (cParam k) (dParam k) u
  let maxU : Fin m → ℕ := fun k => cParam k + dParam k
  have hf_supp : ∀ k u, maxU k < u → f k u = 0 := fun k u hlt => testForm_eq_zero_of_gt hlt
  -- Step 1: Total energy bound `∑ k, (2 * maxU k + 1) ≤ M`
  have hsum_ϖ : ∑ k : Fin m, ϖ k = w + v := by
    rw [Fin.sum_univ_add]
    congr 1
    · have h1 : ∀ i : Fin p₀, ϖ (Fin.castAdd q₀ i) = ((a i : ℝ) + 1 / 2) / w := by
        intro i; simp [ϖ, i.2]
      simp_rw [h1]
      exact sum_strictPart_weight he A
    · have h2 : ∀ j : Fin q₀, ϖ (Fin.natAdd p₀ j) = ((b j : ℝ) + 1 / 2) / v := by
        intro j
        have hnot : ¬ (Fin.natAdd p₀ j).1 < p₀ := by simp
        simp only [ϖ, dif_neg hnot, Fin.val_natAdd, Nat.add_sub_cancel_left]
      simp_rw [h2]
      exact sum_strictPart_weight hg B
  have hMh : ∑ k : Fin m, (2 * maxU k + 1) ≤ M := by
    have hreal : ((∑ k : Fin m, (2 * maxU k + 1) : ℕ) : ℝ) ≤
        ((e + g + p₀ + q₀ : ℕ) : ℝ) + 4 * v * w := by
      rw [Nat.cast_sum, Fin.sum_univ_add]
      have hleft : (∑ i : Fin p₀, ((2 * maxU (Fin.castAdd q₀ i) + 1 : ℕ) : ℝ)) ≤
          (e : ℝ) + 2 * v * w + (p₀ : ℝ) := by
        have hterm : ∀ i : Fin p₀, ((2 * maxU (Fin.castAdd q₀ i) + 1 : ℕ) : ℝ) ≤
            ((2 * a i + 1 : ℕ) : ℝ) + 2 * v * (((a i : ℝ) + 1 / 2) / w) + 1 := by
          intro i
          have hfl : (dParam (Fin.castAdd q₀ i) : ℝ) ≤ v * (((a i : ℝ) + 1 / 2) / w) + 1 / 2 := by
            simp only [dParam, Fin.val_castAdd, dif_pos i.2]
            exact Nat.floor_le (by positivity)
          have hcp : cParam (Fin.castAdd q₀ i) = a i := by simp [cParam, i.2]
          simp only [maxU, hcp]
          push_cast
          linarith only [hfl]
        calc (∑ i : Fin p₀, ((2 * maxU (Fin.castAdd q₀ i) + 1 : ℕ) : ℝ))
            ≤ ∑ i : Fin p₀, (((2 * a i + 1 : ℕ) : ℝ) + 2 * v * (((a i : ℝ) + 1 / 2) / w) + 1) :=
              Finset.sum_le_sum fun i _ => hterm i
          _ = (∑ i : Fin p₀, ((2 * a i + 1 : ℕ) : ℝ)) +
              2 * v * (∑ i : Fin p₀, (((a i : ℝ) + 1 / 2) / w)) + (p₀ : ℝ) := by
              simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul, mul_one]
          _ = (e : ℝ) + 2 * v * w + (p₀ : ℝ) := by
              have h1 : (∑ i : Fin p₀, ((2 * a i + 1 : ℕ) : ℝ)) = (e : ℝ) := by
                exact_mod_cast sum_strictPart_sort A
              rw [h1, sum_strictPart_weight he A]
      have hright : (∑ j : Fin q₀, ((2 * maxU (Fin.natAdd p₀ j) + 1 : ℕ) : ℝ)) ≤
          (g : ℝ) + 2 * w * v + (q₀ : ℝ) := by
        have hterm : ∀ j : Fin q₀, ((2 * maxU (Fin.natAdd p₀ j) + 1 : ℕ) : ℝ) ≤
            ((2 * b j + 1 : ℕ) : ℝ) + 2 * w * (((b j : ℝ) + 1 / 2) / v) + 1 := by
          intro j
          have hnot : ¬ (Fin.natAdd p₀ j).1 < p₀ := by simp
          have hfl : (cParam (Fin.natAdd p₀ j) : ℝ) ≤ w * (((b j : ℝ) + 1 / 2) / v) + 1 / 2 := by
            simp only [cParam, dif_neg hnot, Fin.val_natAdd, Nat.add_sub_cancel_left]
            exact Nat.floor_le (by positivity)
          have hdp : dParam (Fin.natAdd p₀ j) = b j := by
            simp only [dParam, dif_neg hnot, Fin.val_natAdd, Nat.add_sub_cancel_left]
          simp only [maxU, hdp]
          push_cast
          linarith only [hfl]
        calc (∑ j : Fin q₀, ((2 * maxU (Fin.natAdd p₀ j) + 1 : ℕ) : ℝ))
            ≤ ∑ j : Fin q₀, (((2 * b j + 1 : ℕ) : ℝ) + 2 * w * (((b j : ℝ) + 1 / 2) / v) + 1) :=
              Finset.sum_le_sum fun j _ => hterm j
          _ = (∑ j : Fin q₀, ((2 * b j + 1 : ℕ) : ℝ)) +
              2 * w * (∑ j : Fin q₀, (((b j : ℝ) + 1 / 2) / v)) + (q₀ : ℝ) := by
              simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul, mul_one]
          _ = (g : ℝ) + 2 * w * v + (q₀ : ℝ) := by
              have h1 : (∑ j : Fin q₀, ((2 * b j + 1 : ℕ) : ℝ)) = (g : ℝ) := by
                exact_mod_cast sum_strictPart_sort B
              rw [h1, sum_strictPart_weight hg B]
      push_cast at hleft hright ⊢
      linarith only [hleft, hright]
    have hp_sq : p₀ ≤ Nat.sqrt e := strictPart_card_le_sqrt A
    have hq_sq : q₀ ≤ Nat.sqrt g := strictPart_card_le_sqrt B
    by_cases hbase : ∑ k : Fin m, (2 * maxU k + 1) ≤ e + g + p₀ + q₀
    · omega
    · set D : ℕ := (∑ k : Fin m, (2 * maxU k + 1)) - (e + g + p₀ + q₀)
      have hD_real : (D : ℝ) ≤ 4 * v * w := by
        have h1 : ((D : ℕ) : ℝ) = ((∑ k : Fin m, (2 * maxU k + 1) : ℕ) : ℝ) - ((e + g + p₀ + q₀ : ℕ) : ℝ) := by
          rw [Nat.cast_sub (le_of_not_ge hbase)]
        linarith only [h1, hreal]
      have hD_sq_real : ((D * D : ℕ) : ℝ) ≤ ((4 * e * g : ℕ) : ℝ) := by
        have h4vw_sq : (4 * v * w) ^ 2 = ((4 * e * g : ℕ) : ℝ) := by
          have hv2 : v ^ 2 = (g : ℝ) / 2 := Real.sq_sqrt (by positivity)
          have hw2 : w ^ 2 = (e : ℝ) / 2 := Real.sq_sqrt (by positivity)
          calc (4 * v * w) ^ 2 = 16 * v ^ 2 * w ^ 2 := by ring
            _ = 16 * ((g : ℝ) / 2) * ((e : ℝ) / 2) := by rw [hv2, hw2]
            _ = ((4 * e * g : ℕ) : ℝ) := by push_cast; ring
        have hD_nn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
        have hsq : (D : ℝ) ^ 2 ≤ (4 * v * w) ^ 2 := by nlinarith only [hD_real, hD_nn]
        rw [h4vw_sq] at hsq
        simpa [sq] using hsq
      have hD_le : D ≤ Nat.sqrt (4 * e * g) := Nat.le_sqrt.mpr (by exact_mod_cast hD_sq_real)
      omega
  have hMu : ∀ k : Fin m, maxU k < M + 1 := by
    intro k
    have hle : 2 * maxU k + 1 ≤ M := le_trans
      (Finset.single_le_sum (f := fun i => 2 * maxU i + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)) hMh
    omega
  -- Step 2: Weight inequalities for `f` and `P`
  let P : Fin m → ℕ → ℤ := fun k bv => ∑ u : Fin (M + 1), f k u.1 * twoPtKernelZ u.1 bv
  have hwt_f : ∀ (k : Fin m) (ℓ : ℕ), f k ℓ ≠ 0 →
      ϖ k ≤ ((ℓ : ℝ) + 1 / 2) / w ∧
      (((ℓ : ℝ) + 1 / 2) / w = ϖ k → ∃ hk : k.1 < p₀, ℓ = a ⟨k.1, hk⟩) := by
    intro k ℓ hne
    have hge_c : cParam k ≤ ℓ := by
      by_contra hlt
      exact hne (testForm_eq_zero_of_lt (lt_of_not_ge hlt))
    by_cases hk : k.1 < p₀
    · have hc : cParam k = a ⟨k.1, hk⟩ := by simp [cParam, hk]
      have hϖ : ϖ k = ((a ⟨k.1, hk⟩ : ℝ) + 1 / 2) / w := by simp [ϖ, hk]
      rw [hc] at hge_c
      rw [hϖ]
      constructor
      · apply div_le_div_of_nonneg_right _ (le_of_lt hw_pos)
        have : (a ⟨k.1, hk⟩ : ℝ) ≤ (ℓ : ℝ) := Nat.cast_le.mpr hge_c
        linarith only [this]
      · intro heq
        have hnum : (ℓ : ℝ) + 1 / 2 = (a ⟨k.1, hk⟩ : ℝ) + 1 / 2 := (div_left_inj' (ne_of_gt hw_pos)).mp heq
        have hnat : (ℓ : ℝ) = (a ⟨k.1, hk⟩ : ℝ) := by linarith only [hnum]
        exact ⟨hk, by exact_mod_cast hnat⟩
    · have hϖ : ϖ k = ((b ⟨k.1 - p₀, by omega⟩ : ℝ) + 1 / 2) / v := by simp [ϖ, hk]
      have hfl : w * ϖ k + 1 / 2 < (cParam k : ℝ) + 1 := by
        simp only [cParam, dif_neg hk, hϖ]
        exact Nat.lt_floor_add_one _
      have hlt_strict : ϖ k < ((ℓ : ℝ) + 1 / 2) / w := by
        rw [lt_div_iff₀ hw_pos, mul_comm]
        have hle_r : (cParam k : ℝ) ≤ (ℓ : ℝ) := Nat.cast_le.mpr hge_c
        linarith only [hfl, hle_r]
      exact ⟨le_of_lt hlt_strict, fun heq => absurd heq.symm (ne_of_lt hlt_strict)⟩
  have hwt_P : ∀ (k : Fin m) (bv : ℕ), P k bv ≠ 0 →
      ϖ k ≤ ((bv : ℝ) + 1 / 2) / v ∧
      (((bv : ℝ) + 1 / 2) / v = ϖ k → ∃ hk : ¬ k.1 < p₀, bv = b ⟨k.1 - p₀, by omega⟩) := by
    intro k bv hne
    have hge_d : dParam k ≤ bv := by
      by_contra hlt
      exact hne (testForm_pairing_eq_zero_of_lt (hMu k) (lt_of_not_ge hlt))
    by_cases hk : k.1 < p₀
    · have hϖ : ϖ k = ((a ⟨k.1, hk⟩ : ℝ) + 1 / 2) / w := by simp [ϖ, hk]
      have hfl : v * ϖ k + 1 / 2 < (dParam k : ℝ) + 1 := by
        simp only [dParam, dif_pos hk, hϖ]
        exact Nat.lt_floor_add_one _
      have hlt_strict : ϖ k < ((bv : ℝ) + 1 / 2) / v := by
        rw [lt_div_iff₀ hv_pos, mul_comm]
        have hle_r : (dParam k : ℝ) ≤ (bv : ℝ) := Nat.cast_le.mpr hge_d
        linarith only [hfl, hle_r]
      exact ⟨le_of_lt hlt_strict, fun heq => absurd heq.symm (ne_of_lt hlt_strict)⟩
    · have hd : dParam k = b ⟨k.1 - p₀, by omega⟩ := by simp [dParam, hk]
      have hϖ : ϖ k = ((b ⟨k.1 - p₀, by omega⟩ : ℝ) + 1 / 2) / v := by simp [ϖ, hk]
      rw [hd] at hge_d
      rw [hϖ]
      constructor
      · apply div_le_div_of_nonneg_right _ (le_of_lt hv_pos)
        have : (b ⟨k.1 - p₀, by omega⟩ : ℝ) ≤ (bv : ℝ) := Nat.cast_le.mpr hge_d
        linarith only [this]
      · intro heq
        have hnum : (bv : ℝ) + 1 / 2 = (b ⟨k.1 - p₀, by omega⟩ : ℝ) + 1 / 2 := (div_left_inj' (ne_of_gt hv_pos)).mp heq
        have hnat : (bv : ℝ) = (b ⟨k.1 - p₀, by omega⟩ : ℝ) := by linarith only [hnum]
        exact ⟨hk, by exact_mod_cast hnat⟩
  -- Step 3: Canonical subset `S₀star = {k | p₀ ≤ k.1}` and its exact properties
  let S₀star : Finset (Fin m) := Finset.univ.filter fun k : Fin m => p₀ ≤ k.1
  have hsub_S0star : sublistVec (id : Fin m → Fin m) S₀star = List.ofFn (Fin.natAdd p₀ : Fin q₀ → Fin m) := by
    unfold sublistVec
    rw [List.map_id]
    have hsplit : List.finRange m =
        List.ofFn (Fin.castAdd q₀ : Fin p₀ → Fin m) ++ List.ofFn (Fin.natAdd p₀ : Fin q₀ → Fin m) := by
      apply List.ext_getElem
      · simp [m]
      · intro idx hi1 hi2
        by_cases hlt : idx < p₀
        · rw [List.getElem_append_left (by simpa using hlt)]
          apply Fin.ext; simp
        · rw [List.getElem_append_right (by simpa using le_of_not_gt hlt)]
          apply Fin.ext; simp; omega
    rw [hsplit, List.filter_append]
    have hf1 : (List.ofFn (Fin.castAdd q₀ : Fin p₀ → Fin m)).filter (fun i => decide (i ∈ S₀star)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      rw [List.mem_ofFn] at hx; rcases hx with ⟨i, rfl⟩
      simp [S₀star]
    have hf2 : (List.ofFn (Fin.natAdd p₀ : Fin q₀ → Fin m)).filter (fun i => decide (i ∈ S₀star)) =
        List.ofFn (Fin.natAdd p₀ : Fin q₀ → Fin m) := by
      rw [List.filter_eq_self]
      intro x hx
      rw [List.mem_ofFn] at hx; rcases hx with ⟨j, rfl⟩
      simp [S₀star]
    rw [hf1, hf2, List.nil_append]
  have hsub_S0star_c : sublistVec (id : Fin m → Fin m) S₀starᶜ = List.ofFn (Fin.castAdd q₀ : Fin p₀ → Fin m) := by
    unfold sublistVec
    rw [List.map_id]
    have hsplit : List.finRange m =
        List.ofFn (Fin.castAdd q₀ : Fin p₀ → Fin m) ++ List.ofFn (Fin.natAdd p₀ : Fin q₀ → Fin m) := by
      apply List.ext_getElem
      · simp [m]
      · intro idx hi1 hi2
        by_cases hlt : idx < p₀
        · rw [List.getElem_append_left (by simpa using hlt)]
          apply Fin.ext; simp
        · rw [List.getElem_append_right (by simpa using le_of_not_gt hlt)]
          apply Fin.ext; simp; omega
    rw [hsplit, List.filter_append]
    have hf1 : (List.ofFn (Fin.castAdd q₀ : Fin p₀ → Fin m)).filter (fun i => decide (i ∈ S₀starᶜ)) =
        List.ofFn (Fin.castAdd q₀ : Fin p₀ → Fin m) := by
      rw [List.filter_eq_self]
      intro x hx
      rw [List.mem_ofFn] at hx; rcases hx with ⟨i, rfl⟩
      simp [S₀star]
    have hf2 : (List.ofFn (Fin.natAdd p₀ : Fin q₀ → Fin m)).filter (fun i => decide (i ∈ S₀starᶜ)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      rw [List.mem_ofFn] at hx; rcases hx with ⟨j, rfl⟩
      simp [S₀star]
    rw [hf1, hf2, List.append_nil]
  have hcard_S0star : S₀star.card = q₀ := by
    rw [← sublistVec_length id S₀star, hsub_S0star, List.length_ofFn]
  have hcard_S0star_c : S₀starᶜ.card = p₀ := by
    rw [← sublistVec_length id S₀starᶜ, hsub_S0star_c, List.length_ofFn]
  have hsidx_S0star : ∀ j : Fin S₀star.card, (sortedIdx S₀star j).1 = p₀ + j.1 := by
    intro j
    simp only [sortedIdx, hsub_S0star, List.getElem_ofFn, Fin.val_natAdd]
  have hsidx_S0star_c : ∀ i : Fin S₀starᶜ.card, (sortedIdx S₀starᶜ i).1 = i.1 := by
    intro i
    simp only [sortedIdx, hsub_S0star_c, List.getElem_ofFn, Fin.val_castAdd]
  -- Sign factor `ε ∈ {±1}` at `(A, B)`
  let ε : ℤ := (-1 : ℤ) ^ (subsetInv S₀star + q₀ * p₀) * (-1 : ℤ) ^ (q₀ * (q₀ - 1) / 2) * (-1 : ℤ) ^ q₀
  have hε_sq : ε * ε = 1 := by
    simp only [ε]
    calc ((-1 : ℤ) ^ (subsetInv S₀star + q₀ * p₀) * (-1 : ℤ) ^ (q₀ * (q₀ - 1) / 2) * (-1 : ℤ) ^ q₀) *
         ((-1 : ℤ) ^ (subsetInv S₀star + q₀ * p₀) * (-1 : ℤ) ^ (q₀ * (q₀ - 1) / 2) * (-1 : ℤ) ^ q₀)
        = ((-1 : ℤ) ^ (subsetInv S₀star + q₀ * p₀)) ^ 2 *
          ((-1 : ℤ) ^ (q₀ * (q₀ - 1) / 2)) ^ 2 * ((-1 : ℤ) ^ q₀) ^ 2 := by ring
      _ = 1 := by
          rw [← pow_mul, ← pow_mul, ← pow_mul, mul_comm _ 2, mul_comm _ 2, mul_comm q₀ 2,
            pow_mul, pow_mul, pow_mul]
          norm_num
  refine ⟨fun h H => ε * wedgeExpandCoeff f H, fun A' B' => ?_⟩
  have hpull_ε :
      (∑ h : Fin (M + 1), ∑ H : StrictPart h.1, ε * wedgeExpandCoeff f H * twoPtFusionDef e g h.1 H B' A') =
      ε * ∑ h : Fin (M + 1), ∑ H : StrictPart h.1, wedgeExpandCoeff f H * twoPtFusionDef e g h.1 H B' A' := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro h _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro H _; ring
  rw [hpull_ε, twoPtFusion_wedge_expand f maxU hf_supp hMu hMh B' A']
  set q := B'.1.card
  set p := A'.1.card
  set b' : Fin q → ℕ := fun j => (B'.1.sort (· ≤ ·))[j.1]'(by rw [Finset.length_sort]; exact j.2)
  set a' : Fin p → ℕ := fun c => (A'.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort]; exact c.2)
  -- Step 4: Weight rigidity — ANY nonzero `(S₀, S₁, β, τ)` forces `S₀ = S₀star`, `S₁ = univ`, `A' = A`, `B' = B`, `β = 1`, `τ = 1`!
  have hrigid : ∀ (S₀ : Finset (Fin m)) (S₁ : Finset (Fin q))
      (hr : S₀.card = S₁.card) (ht : S₀ᶜ.card + S₁ᶜ.card = p)
      (β : Equiv.Perm (Fin S₀.card)) (τ : Equiv.Perm (Fin (S₀ᶜ.card + S₁ᶜ.card))),
      (∀ i : Fin S₀.card, P (sortedIdx S₀ i) (b' (sortedIdx S₁ (Fin.cast hr (β i)))) ≠ 0) →
      (∀ i : Fin S₀ᶜ.card, f (sortedIdx S₀ᶜ i) (a' (Fin.cast ht (τ (Fin.castAdd S₁ᶜ.card i)))) ≠ 0) →
      S₀ = S₀star ∧ S₁ = Finset.univ ∧ A' = A ∧ B' = B ∧
      (∀ i : Fin S₀.card, (β i).1 = i.1) ∧
      (∀ i : Fin S₀ᶜ.card, (τ (Fin.castAdd S₁ᶜ.card i)).1 = i.1) := by
    intro S₀ S₁ hr ht β τ hP_nz hf_nz
    -- Sum of weights over `S₀` ≤ sum over `S₁` ≤ `v`
    have hS0_le : ∑ k ∈ S₀, ϖ k ≤ ∑ j ∈ S₁, ((b' j : ℝ) + 1 / 2) / v := by
      have hL : ∑ k ∈ S₀, ϖ k = ∑ i : Fin S₀.card, ϖ (sortedIdx S₀ i) := by
        symm
        refine Finset.sum_bij (fun i _ => sortedIdx S₀ i) (fun i _ => sortedIdx_mem S₀ i)
          (fun _ _ _ _ h => sortedIdx_injective S₀ h)
          (fun k hk => by rcases sortedIdx_surj S₀ hk with ⟨i, rfl⟩; exact ⟨i, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      have hR : ∑ j ∈ S₁, ((b' j : ℝ) + 1 / 2) / v =
          ∑ i : Fin S₀.card, ((b' (sortedIdx S₁ (Fin.cast hr (β i))) : ℝ) + 1 / 2) / v := by
        symm
        refine Finset.sum_bij (fun i _ => sortedIdx S₁ (Fin.cast hr (β i)))
          (fun i _ => sortedIdx_mem S₁ _)
          (fun i₁ _ i₂ _ h => β.injective (Fin.ext (by
            have := congrArg Fin.val (sortedIdx_injective S₁ h); simpa using this)))
          (fun j hj => by
            rcases sortedIdx_surj S₁ hj with ⟨y, rfl⟩
            exact ⟨β.symm (Fin.cast hr.symm y), Finset.mem_univ _, by simp⟩)
          (fun _ _ => rfl)
      rw [hL, hR]
      exact Finset.sum_le_sum fun i _ => (hwt_P _ _ (hP_nz i)).1
    have hS1_le : ∑ j ∈ S₁, ((b' j : ℝ) + 1 / 2) / v ≤ v := by
      change ∑ j ∈ S₁, ((b' j : ℝ) + 1 / 2) / Real.sqrt ((g : ℝ) / 2) ≤ Real.sqrt ((g : ℝ) / 2)
      conv_rhs => rw [← sum_strictPart_weight hg B']
      exact Finset.sum_le_univ_sum_of_nonneg fun j => by positivity
    -- Sum of weights over `S₀ᶜ` ≤ sum over image in `Fin p` ≤ `w`
    let imgA : Finset (Fin p) := Finset.univ.image fun i : Fin S₀ᶜ.card => Fin.cast ht (τ (Fin.castAdd S₁ᶜ.card i))
    have himgA_inj : Function.Injective (fun i : Fin S₀ᶜ.card => Fin.cast ht (τ (Fin.castAdd S₁ᶜ.card i))) := by
      intro i₁ i₂ h
      have h1 : τ (Fin.castAdd S₁ᶜ.card i₁) = τ (Fin.castAdd S₁ᶜ.card i₂) :=
        Fin.ext (by simpa using congrArg Fin.val h)
      exact Fin.castAdd_injective S₀ᶜ.card S₁ᶜ.card (τ.injective h1)
    have hS0c_le : ∑ k ∈ S₀ᶜ, ϖ k ≤ ∑ c ∈ imgA, ((a' c : ℝ) + 1 / 2) / w := by
      have hL : ∑ k ∈ S₀ᶜ, ϖ k = ∑ i : Fin S₀ᶜ.card, ϖ (sortedIdx S₀ᶜ i) := by
        symm
        refine Finset.sum_bij (fun i _ => sortedIdx S₀ᶜ i) (fun i _ => sortedIdx_mem S₀ᶜ i)
          (fun _ _ _ _ h => sortedIdx_injective S₀ᶜ h)
          (fun k hk => by rcases sortedIdx_surj S₀ᶜ hk with ⟨i, rfl⟩; exact ⟨i, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      have hR : ∑ c ∈ imgA, ((a' c : ℝ) + 1 / 2) / w =
          ∑ i : Fin S₀ᶜ.card, ((a' (Fin.cast ht (τ (Fin.castAdd S₁ᶜ.card i))) : ℝ) + 1 / 2) / w :=
        Finset.sum_image fun i₁ _ i₂ _ h => himgA_inj h
      rw [hL, hR]
      exact Finset.sum_le_sum fun i _ => (hwt_f _ _ (hf_nz i)).1
    have himgA_le : ∑ c ∈ imgA, ((a' c : ℝ) + 1 / 2) / w ≤ w := by
      change ∑ c ∈ imgA, ((a' c : ℝ) + 1 / 2) / Real.sqrt ((e : ℝ) / 2) ≤ Real.sqrt ((e : ℝ) / 2)
      conv_rhs => rw [← sum_strictPart_weight he A']
      exact Finset.sum_le_univ_sum_of_nonneg fun c => by positivity
    -- Total sum is `w + v`, forcing all four inequalities to be equalities!
    have htot : ∑ k ∈ S₀, ϖ k + ∑ k ∈ S₀ᶜ, ϖ k = w + v := by
      rw [Finset.sum_add_sum_compl, hsum_ϖ]
    have hS0_eq : ∑ k ∈ S₀, ϖ k = ∑ j ∈ S₁, ((b' j : ℝ) + 1 / 2) / v := by
      linarith only [hS0_le, hS1_le, hS0c_le, himgA_le, htot]
    have hS1_eq : ∑ j ∈ S₁, ((b' j : ℝ) + 1 / 2) / v = v := by
      linarith only [hS0_le, hS1_le, hS0c_le, himgA_le, htot]
    have hS0c_eq : ∑ k ∈ S₀ᶜ, ϖ k = ∑ c ∈ imgA, ((a' c : ℝ) + 1 / 2) / w := by
      linarith only [hS0_le, hS1_le, hS0c_le, himgA_le, htot]
    -- Deduce `S₁ = univ` from `hS1_eq`
    have hS1_univ : S₁ = Finset.univ := by
      ext j
      simp only [Finset.mem_univ, iff_true]
      by_contra hnot
      have hadd := Finset.sum_add_sum_compl S₁ (fun x : Fin q => ((b' x : ℝ) + 1 / 2) / v)
      rw [sum_strictPart_weight hg B', hS1_eq] at hadd
      have hpos_j : (0 : ℝ) < ((b' j : ℝ) + 1 / 2) / v := by positivity
      have hle_c : ((b' j : ℝ) + 1 / 2) / v ≤ ∑ x ∈ S₁ᶜ, ((b' x : ℝ) + 1 / 2) / v :=
        Finset.single_le_sum (f := fun x : Fin q => ((b' x : ℝ) + 1 / 2) / v)
          (fun x _ => by positivity) (Finset.mem_compl.mpr hnot)
      linarith only [hadd, hpos_j, hle_c]
    -- Pointwise equality on `S₀` and `S₀ᶜ`
    have hpt_S0 : ∀ i : Fin S₀.card,
        ∃ hk : ¬ (sortedIdx S₀ i).1 < p₀,
          b' (sortedIdx S₁ (Fin.cast hr (β i))) = b ⟨(sortedIdx S₀ i).1 - p₀, by omega⟩ := by
      have hsum_eq : (∑ i : Fin S₀.card, ϖ (sortedIdx S₀ i)) =
          ∑ i : Fin S₀.card, ((b' (sortedIdx S₁ (Fin.cast hr (β i))) : ℝ) + 1 / 2) / v := by
        have hL : ∑ k ∈ S₀, ϖ k = ∑ i : Fin S₀.card, ϖ (sortedIdx S₀ i) := by
          symm
          refine Finset.sum_bij (fun i _ => sortedIdx S₀ i) (fun i _ => sortedIdx_mem S₀ i)
            (fun _ _ _ _ h => sortedIdx_injective S₀ h)
            (fun k hk => by rcases sortedIdx_surj S₀ hk with ⟨i, rfl⟩; exact ⟨i, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)
        have hR : ∑ j ∈ S₁, ((b' j : ℝ) + 1 / 2) / v =
            ∑ i : Fin S₀.card, ((b' (sortedIdx S₁ (Fin.cast hr (β i))) : ℝ) + 1 / 2) / v := by
          symm
          refine Finset.sum_bij (fun i _ => sortedIdx S₁ (Fin.cast hr (β i)))
            (fun i _ => sortedIdx_mem S₁ _)
            (fun i₁ _ i₂ _ h => β.injective (Fin.ext (by
              have := congrArg Fin.val (sortedIdx_injective S₁ h); simpa using this)))
            (fun j hj => by
              rcases sortedIdx_surj S₁ hj with ⟨y, rfl⟩
              exact ⟨β.symm (Fin.cast hr.symm y), Finset.mem_univ _, by simp⟩)
            (fun _ _ => rfl)
        rw [← hL, ← hR, hS0_eq]
      have hall := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
        (fun i _ => (hwt_P _ _ (hP_nz i)).1)).mp hsum_eq
      intro i
      exact (hwt_P _ _ (hP_nz i)).2 (hall i (Finset.mem_univ i)).symm
    have hpt_S0c : ∀ i : Fin S₀ᶜ.card,
        ∃ hk : (sortedIdx S₀ᶜ i).1 < p₀,
          a' (Fin.cast ht (τ (Fin.castAdd S₁ᶜ.card i))) = a ⟨(sortedIdx S₀ᶜ i).1, hk⟩ := by
      have hsum_eq : (∑ i : Fin S₀ᶜ.card, ϖ (sortedIdx S₀ᶜ i)) =
          ∑ i : Fin S₀ᶜ.card, ((a' (Fin.cast ht (τ (Fin.castAdd S₁ᶜ.card i))) : ℝ) + 1 / 2) / w := by
        have hL : ∑ k ∈ S₀ᶜ, ϖ k = ∑ i : Fin S₀ᶜ.card, ϖ (sortedIdx S₀ᶜ i) := by
          symm
          refine Finset.sum_bij (fun i _ => sortedIdx S₀ᶜ i) (fun i _ => sortedIdx_mem S₀ᶜ i)
            (fun _ _ _ _ h => sortedIdx_injective S₀ᶜ h)
            (fun k hk => by rcases sortedIdx_surj S₀ᶜ hk with ⟨i, rfl⟩; exact ⟨i, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)
        have hR : ∑ c ∈ imgA, ((a' c : ℝ) + 1 / 2) / w =
            ∑ i : Fin S₀ᶜ.card, ((a' (Fin.cast ht (τ (Fin.castAdd S₁ᶜ.card i))) : ℝ) + 1 / 2) / w :=
          Finset.sum_image fun i₁ _ i₂ _ h => himgA_inj h
        rw [← hL, ← hR, hS0c_eq]
      have hall := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
        (fun i _ => (hwt_f _ _ (hf_nz i)).1)).mp hsum_eq
      intro i
      exact (hwt_f _ _ (hf_nz i)).2 (hall i (Finset.mem_univ i)).symm
    -- Deduce `S₀ = S₀star`
    have hS0_star : S₀ = S₀star := by
      ext k
      simp only [S₀star, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hk
        rcases sortedIdx_surj S₀ hk with ⟨i, rfl⟩
        have hnot := (hpt_S0 i).1
        omega
      · intro hge
        by_contra hnot
        rcases sortedIdx_surj S₀ᶜ (Finset.mem_compl.mpr hnot) with ⟨i, hi⟩
        have hlt := (hpt_S0c i).1
        rw [hi] at hlt
        omega
    -- Now transport `β` and `τ` to deduce `B' = B`, `A' = A`, `β = 1`, `τ = 1`
    have hq_eq : q₀ = q := by
      have h1 : S₀.card = q₀ := by rw [hS0_star, hcard_S0star]
      have h2 : S₁.card = q := by rw [hS1_univ]; simp
      omega
    have hp_eq : p₀ = p := by
      have h1 : S₀ᶜ.card = p₀ := by rw [hS0_star, hcard_S0star_c]
      have h2 : S₁ᶜ.card = 0 := by rw [hS1_univ]; simp
      omega
    -- `B' = B` and `(β i).1 = i.1`
    let eQ : Fin q₀ ≃ Fin S₀.card := (Fin.castOrderIso (by rw [hS0_star, hcard_S0star])).toEquiv.symm
    let eB' : Fin q₀ ≃ Fin q := (Fin.castOrderIso hq_eq).toEquiv
    let σB : Equiv.Perm (Fin q₀) := eQ.trans (β.trans eQ.symm)
    have hσB_eq : ∀ j : Fin q₀, b j = (b' ∘ eB') (σB j) := by
      intro j
      have hpt := (hpt_S0 (eQ j)).2
      have hval_s0 : (sortedIdx S₀ (eQ j)).1 = p₀ + j.1 := by
        rw [sortedIdx_congr hS0_star, hsidx_S0star]; simp [eQ]
      have hval_s1 : (sortedIdx S₁ (Fin.cast hr (β (eQ j)))).1 = (σB j).1 := by
        rw [sortedIdx_congr hS1_univ, sortedIdx_univ]; simp only [Fin.val_cast, σB, eQ]; rfl
      have h1 : (⟨(sortedIdx S₀ (eQ j)).1 - p₀, by omega⟩ : Fin q₀) = j := Fin.ext (by simp [hval_s0])
      have h2 : sortedIdx S₁ (Fin.cast hr (β (eQ j))) = eB' (σB j) := Fin.ext (by simp [hval_s1, eB'])
      rw [h1, h2] at hpt
      exact hpt.symm
    have hB_mono : StrictMono (b' ∘ eB') := fun i j hlt =>
      strictMono_sorted_strictPart B' (Fin.mk_lt_mk.mpr (by simpa [eB'] using hlt))
    obtain ⟨hσB1, hb_eq⟩ := strictMono_perm_eq_one (strictMono_sorted_strictPart B) hB_mono σB hσB_eq
    have hB'_eq : B' = B := (strictPart_eq_of_sort_eq hq_eq (fun j => by
      have := congrFun hb_eq j; simpa [b, b', eB'] using this)).symm
    have hβ_id : ∀ i : Fin S₀.card, (β i).1 = i.1 := by
      intro i
      have hi := congrArg (fun φ : Equiv.Perm (Fin q₀) => (φ (eQ.symm i)).1) hσB1
      simpa [σB, eQ] using hi
    -- `A' = A` and `(τ (castAdd i)).1 = i.1`
    have hS1c_zero : S₁ᶜ.card = 0 := by rw [hS1_univ]; simp
    let eP : Fin p₀ ≃ Fin (S₀ᶜ.card + S₁ᶜ.card) :=
      (Fin.castOrderIso (by rw [hS0_star, hcard_S0star_c, hS1c_zero]; omega)).toEquiv
    let eA' : Fin p₀ ≃ Fin p := (Fin.castOrderIso hp_eq).toEquiv
    let σA : Equiv.Perm (Fin p₀) := eP.trans (τ.trans eP.symm)
    have hσA_eq : ∀ i : Fin p₀, a i = (a' ∘ eA') (σA i) := by
      intro i
      let i' : Fin S₀ᶜ.card := ⟨i.1, by rw [hS0_star, hcard_S0star_c]; exact i.2⟩
      have hpt := (hpt_S0c i').2
      have hval_s0c : (sortedIdx S₀ᶜ i').1 = i.1 := by
        rw [sortedIdx_congr (congrArg (fun S : Finset (Fin m) => Sᶜ) hS0_star), hsidx_S0star_c]; rfl
      have h1 : (⟨(sortedIdx S₀ᶜ i').1, by omega⟩ : Fin p₀) = i := Fin.ext hval_s0c
      have h2 : Fin.cast ht (τ (Fin.castAdd S₁ᶜ.card i')) = eA' (σA i) := by
        apply Fin.ext
        have harg : Fin.castAdd S₁ᶜ.card i' = eP i := Fin.ext (by simp [i', eP])
        rw [harg]; simp [σA, eP, eA']
      rw [h1, h2] at hpt
      exact hpt.symm
    have hA_mono : StrictMono (a' ∘ eA') := fun i j hlt =>
      strictMono_sorted_strictPart A' (Fin.mk_lt_mk.mpr (by simpa [eA'] using hlt))
    obtain ⟨hσA1, ha_eq⟩ := strictMono_perm_eq_one (strictMono_sorted_strictPart A) hA_mono σA hσA_eq
    have hA'_eq : A' = A := (strictPart_eq_of_sort_eq hp_eq (fun i => by
      have := congrFun ha_eq i; simpa [a, a', eA'] using this)).symm
    have hτ_id : ∀ i : Fin S₀ᶜ.card, (τ (Fin.castAdd S₁ᶜ.card i)).1 = i.1 := by
      intro i
      have hi := congrArg (fun φ : Equiv.Perm (Fin p₀) => (φ (eP.symm (Fin.castAdd S₁ᶜ.card i))).1) hσA1
      simpa [σA, eP] using hi
    exact ⟨hS0_star, hS1_univ, hA'_eq, hB'_eq, hβ_id, hτ_id⟩
  -- Step 5: Evaluate the double sum over `(S₀, S₁)` using `hrigid`
  have hdouble :
      (∑ S₀ : Finset (Fin m), ∑ S₁ : Finset (Fin q),
        (-1 : ℤ) ^ (subsetInv S₀ + subsetInv S₁ + S₁.card * S₀ᶜ.card) *
        (if hr : S₀.card = S₁.card then
          (-1 : ℤ) ^ (S₀.card * (S₀.card - 1) / 2) *
            ∑ β : Equiv.Perm (Fin S₀.card), (Equiv.Perm.sign β : ℤ) *
              ∏ i : Fin S₀.card, P (sortedIdx S₀ i) (b' (sortedIdx S₁ (Fin.cast hr (β i))))
         else 0) *
        (if ht : S₀ᶜ.card + S₁ᶜ.card = p then
          ∑ τ : Equiv.Perm (Fin (S₀ᶜ.card + S₁ᶜ.card)), (Equiv.Perm.sign τ : ℤ) *
            (∏ i : Fin S₀ᶜ.card, f (sortedIdx S₀ᶜ i) (a' (Fin.cast ht (τ (Fin.castAdd S₁ᶜ.card i))))) *
            (∏ j : Fin S₁ᶜ.card,
              (Nat.choose (a' (Fin.cast ht (τ (Fin.natAdd S₀ᶜ.card j)))) (b' (sortedIdx S₁ᶜ j)) : ℤ))
         else 0)) =
      if A' = A ∧ B' = B then ε else 0 := by
    by_cases hAB : A' = A ∧ B' = B
    · rcases hAB with ⟨rfl, rfl⟩
      rw [if_pos ⟨rfl, rfl⟩]
      -- Only `S₀ = S₀star` and `S₁ = univ` survive
      rw [Finset.sum_eq_single S₀star]
      · rw [Finset.sum_eq_single (Finset.univ : Finset (Fin q₀))]
        · have hr0 : S₀star.card = (Finset.univ : Finset (Fin q₀)).card := by simp [hcard_S0star]
          have ht0 : S₀starᶜ.card + (Finset.univ : Finset (Fin q₀))ᶜ.card = p₀ := by simp [hcard_S0star_c]
          rw [dif_pos hr0, dif_pos ht0]
          have hsign : (-1 : ℤ) ^ (subsetInv S₀star + subsetInv (Finset.univ : Finset (Fin q₀)) +
              (Finset.univ : Finset (Fin q₀)).card * S₀starᶜ.card) =
              (-1 : ℤ) ^ (subsetInv S₀star + q₀ * p₀) := by
            simp [subsetInv_univ, hcard_S0star_c]
          -- Only `β = 1` survives
          have hβ_sum :
              (∑ β : Equiv.Perm (Fin S₀star.card), (Equiv.Perm.sign β : ℤ) *
                ∏ i : Fin S₀star.card, P (sortedIdx S₀star i) (b' (sortedIdx Finset.univ (Fin.cast hr0 (β i))))) =
              (-1 : ℤ) ^ q₀ := by
            rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin S₀star.card))]
            · rw [Equiv.Perm.sign_one]
              simp only [Units.val_one, one_mul, Equiv.Perm.coe_one, id_eq]
              have h1 : ∀ i : Fin S₀star.card,
                  P (sortedIdx S₀star i) (b' (sortedIdx Finset.univ (Fin.cast hr0 i))) = -1 := by
                intro i
                have hnot : ¬ (sortedIdx S₀star i).1 < p₀ := by rw [hsidx_S0star]; omega
                have hdp : dParam (sortedIdx S₀star i) = b' (sortedIdx Finset.univ (Fin.cast hr0 i)) := by
                  simp only [dParam, dif_neg hnot]
                  change b ⟨(sortedIdx S₀star i).1 - p₀, _⟩ = b (sortedIdx Finset.univ (Fin.cast hr0 i))
                  congr 1; apply Fin.ext
                  rw [sortedIdx_univ q₀ (Fin.cast hr0 i)]
                  simp only [hsidx_S0star, Nat.add_sub_cancel_left, Fin.val_cast]
                unfold P f
                rw [← hdp]
                exact testForm_pairing_self (hMu (sortedIdx S₀star i))
              simp_rw [h1]
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hcard_S0star]
            · intro β _ hne
              by_contra hnz
              have hP_nz : ∀ i : Fin S₀star.card,
                  P (sortedIdx S₀star i) (b' (sortedIdx Finset.univ (Fin.cast hr0 (β i)))) ≠ 0 := by
                intro i h0; exact hnz (by rw [Finset.prod_eq_zero (Finset.mem_univ i) h0, mul_zero])
              have hf_nz : ∀ i : Fin S₀starᶜ.card,
                  f (sortedIdx S₀starᶜ i) (a' (Fin.cast ht0
                    ((1 : Equiv.Perm (Fin (S₀starᶜ.card + (Finset.univ : Finset (Fin q₀))ᶜ.card)))
                      (Fin.castAdd (Finset.univ : Finset (Fin q₀))ᶜ.card i)))) ≠ 0 := by
                intro i
                have hlt : (sortedIdx S₀starᶜ i).1 < p₀ := by rw [hsidx_S0star_c]; omega
                have hcp : cParam (sortedIdx S₀starᶜ i) =
                    a' (Fin.cast ht0 (Fin.castAdd (Finset.univ : Finset (Fin q₀))ᶜ.card i)) := by
                  simp only [cParam, dif_pos hlt]
                  change a ⟨(sortedIdx S₀starᶜ i).1, hlt⟩ = a (Fin.cast ht0 (Fin.castAdd _ i))
                  congr 1; apply Fin.ext; simp [hsidx_S0star_c]
                simp only [Equiv.Perm.coe_one, id_eq, f, ← hcp, testForm_self]; norm_num
              have hrig := hrigid S₀star Finset.univ hr0 ht0 β 1 hP_nz hf_nz
              exact hne (Equiv.ext fun i => Fin.ext (hrig.2.2.2.2.1 i))
            · intro h; exact absurd (Finset.mem_univ _) h
          -- Only `τ = 1` survives
          have hτ_sum :
              (∑ τ : Equiv.Perm (Fin (S₀starᶜ.card + (Finset.univ : Finset (Fin q₀))ᶜ.card)),
                (Equiv.Perm.sign τ : ℤ) *
                  (∏ i : Fin S₀starᶜ.card, f (sortedIdx S₀starᶜ i) (a' (Fin.cast ht0 (τ (Fin.castAdd _ i))))) *
                  (∏ j : Fin (Finset.univ : Finset (Fin q₀))ᶜ.card,
                    (Nat.choose (a' (Fin.cast ht0 (τ (Fin.natAdd _ j)))) (b' (sortedIdx _ j)) : ℤ))) = 1 := by
            rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin (S₀starᶜ.card + (Finset.univ : Finset (Fin q₀))ᶜ.card)))]
            · rw [Equiv.Perm.sign_one]
              simp only [Units.val_one, one_mul, Equiv.Perm.coe_one, id_eq]
              have hprod1 : (∏ i : Fin S₀starᶜ.card,
                  f (sortedIdx S₀starᶜ i) (a' (Fin.cast ht0 (Fin.castAdd (Finset.univ : Finset (Fin q₀))ᶜ.card i)))) = 1 := by
                apply Finset.prod_eq_one; intro i _
                have hlt : (sortedIdx S₀starᶜ i).1 < p₀ := by rw [hsidx_S0star_c]; omega
                have hcp : cParam (sortedIdx S₀starᶜ i) =
                    a' (Fin.cast ht0 (Fin.castAdd (Finset.univ : Finset (Fin q₀))ᶜ.card i)) := by
                  simp only [cParam, dif_pos hlt]
                  change a ⟨(sortedIdx S₀starᶜ i).1, hlt⟩ = a (Fin.cast ht0 (Fin.castAdd _ i))
                  congr 1; apply Fin.ext; simp [hsidx_S0star_c]
                simp only [f, ← hcp, testForm_self]
              have hprod2 : (∏ j : Fin (Finset.univ : Finset (Fin q₀))ᶜ.card,
                  (Nat.choose (a' (Fin.cast ht0 (Fin.natAdd S₀starᶜ.card j))) (b' (sortedIdx _ j)) : ℤ)) = 1 := by
                apply Finset.prod_eq_one; intro j _; exact absurd j.2 (by simp)
              rw [hprod1, hprod2, mul_one]
            · intro τ _ hne
              by_contra hnz
              have hf_nz : ∀ i : Fin S₀starᶜ.card,
                  f (sortedIdx S₀starᶜ i) (a' (Fin.cast ht0 (τ (Fin.castAdd (Finset.univ : Finset (Fin q₀))ᶜ.card i)))) ≠ 0 := by
                intro i h0; exact hnz (by rw [Finset.prod_eq_zero (Finset.mem_univ i) h0, mul_zero, zero_mul])
              have hP_nz : ∀ i : Fin S₀star.card,
                  P (sortedIdx S₀star i) (b' (sortedIdx Finset.univ (Fin.cast hr0
                    ((1 : Equiv.Perm (Fin S₀star.card)) i)))) ≠ 0 := by
                intro i
                have hnot : ¬ (sortedIdx S₀star i).1 < p₀ := by rw [hsidx_S0star]; omega
                have hdp : dParam (sortedIdx S₀star i) = b' (sortedIdx Finset.univ (Fin.cast hr0 i)) := by
                  simp only [dParam, dif_neg hnot]
                  change b ⟨(sortedIdx S₀star i).1 - p₀, _⟩ = b (sortedIdx Finset.univ (Fin.cast hr0 i))
                  congr 1; apply Fin.ext
                  rw [sortedIdx_univ q₀ (Fin.cast hr0 i)]
                  simp only [hsidx_S0star, Nat.add_sub_cancel_left, Fin.val_cast]
                simp only [Equiv.Perm.coe_one, id_eq, P, f, ← hdp, testForm_pairing_self (hMu _)]; norm_num
              have hrig := hrigid S₀star Finset.univ hr0 ht0 1 τ hP_nz hf_nz
              apply hne; ext x
              have hx_lt : x.1 < S₀starᶜ.card := by have := x.2; simp at this; exact this
              have hx_eq : x = Fin.castAdd (Finset.univ : Finset (Fin q₀))ᶜ.card ⟨x.1, hx_lt⟩ := Fin.ext rfl
              rw [hx_eq]
              exact hrig.2.2.2.2.2 ⟨x.1, hx_lt⟩
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hsign, hβ_sum, hτ_sum, mul_one, hcard_S0star]
          simp only [ε]; ring
        · intro S₁ _ hne
          by_contra hnz
          by_cases hr : S₀star.card = S₁.card
          · by_cases ht : S₀starᶜ.card + S₁ᶜ.card = p₀
            · rw [dif_pos hr, dif_pos ht] at hnz
              have hsumβ : (∑ β : Equiv.Perm (Fin S₀star.card), (Equiv.Perm.sign β : ℤ) *
                  ∏ i : Fin S₀star.card, P (sortedIdx S₀star i) (b' (sortedIdx S₁ (Fin.cast hr (β i))))) ≠ 0 :=
                fun h0 => hnz (by simp [h0])
              have hsumτ : (∑ τ : Equiv.Perm (Fin (S₀starᶜ.card + S₁ᶜ.card)), (Equiv.Perm.sign τ : ℤ) *
                  (∏ i : Fin S₀starᶜ.card, f (sortedIdx S₀starᶜ i) (a' (Fin.cast ht (τ (Fin.castAdd _ i))))) *
                  (∏ j : Fin S₁ᶜ.card, (Nat.choose (a' (Fin.cast ht (τ (Fin.natAdd _ j)))) (b' (sortedIdx _ j)) : ℤ))) ≠ 0 :=
                fun h0 => hnz (by simp [h0])
              rcases Finset.exists_ne_zero_of_sum_ne_zero hsumβ with ⟨β, _, hβ_nz⟩
              rcases Finset.exists_ne_zero_of_sum_ne_zero hsumτ with ⟨τ, _, hτ_nz⟩
              have hP_nz : ∀ i, P (sortedIdx S₀star i) (b' (sortedIdx S₁ (Fin.cast hr (β i)))) ≠ 0 :=
                fun i h0 => hβ_nz (by rw [Finset.prod_eq_zero (Finset.mem_univ i) h0, mul_zero])
              have hf_nz : ∀ i, f (sortedIdx S₀starᶜ i) (a' (Fin.cast ht (τ (Fin.castAdd _ i)))) ≠ 0 :=
                fun i h0 => hτ_nz (by rw [Finset.prod_eq_zero (Finset.mem_univ i) h0, mul_zero, zero_mul])
              exact hne (hrigid S₀star S₁ hr ht β τ hP_nz hf_nz).2.1
            · rw [dif_neg ht, mul_zero] at hnz; exact hnz rfl
          · rw [dif_neg hr, mul_zero, zero_mul] at hnz; exact hnz rfl
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro S₀ _ hne
        apply Finset.sum_eq_zero; intro S₁ _
        by_contra hnz
        by_cases hr : S₀.card = S₁.card
        · by_cases ht : S₀ᶜ.card + S₁ᶜ.card = p₀
          · rw [dif_pos hr, dif_pos ht] at hnz
            have hsumβ : (∑ β : Equiv.Perm (Fin S₀.card), (Equiv.Perm.sign β : ℤ) *
                ∏ i : Fin S₀.card, P (sortedIdx S₀ i) (b' (sortedIdx S₁ (Fin.cast hr (β i))))) ≠ 0 :=
              fun h0 => hnz (by simp [h0])
            have hsumτ : (∑ τ : Equiv.Perm (Fin (S₀ᶜ.card + S₁ᶜ.card)), (Equiv.Perm.sign τ : ℤ) *
                (∏ i : Fin S₀ᶜ.card, f (sortedIdx S₀ᶜ i) (a' (Fin.cast ht (τ (Fin.castAdd _ i))))) *
                (∏ j : Fin S₁ᶜ.card, (Nat.choose (a' (Fin.cast ht (τ (Fin.natAdd _ j)))) (b' (sortedIdx _ j)) : ℤ))) ≠ 0 :=
              fun h0 => hnz (by simp [h0])
            rcases Finset.exists_ne_zero_of_sum_ne_zero hsumβ with ⟨β, _, hβ_nz⟩
            rcases Finset.exists_ne_zero_of_sum_ne_zero hsumτ with ⟨τ, _, hτ_nz⟩
            have hP_nz : ∀ i, P (sortedIdx S₀ i) (b' (sortedIdx S₁ (Fin.cast hr (β i)))) ≠ 0 :=
              fun i h0 => hβ_nz (by rw [Finset.prod_eq_zero (Finset.mem_univ i) h0, mul_zero])
            have hf_nz : ∀ i, f (sortedIdx S₀ᶜ i) (a' (Fin.cast ht (τ (Fin.castAdd _ i)))) ≠ 0 :=
              fun i h0 => hτ_nz (by rw [Finset.prod_eq_zero (Finset.mem_univ i) h0, mul_zero, zero_mul])
            exact hne (hrigid S₀ S₁ hr ht β τ hP_nz hf_nz).1
          · rw [dif_neg ht, mul_zero] at hnz; exact hnz rfl
        · rw [dif_neg hr, mul_zero, zero_mul] at hnz; exact hnz rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hAB]
      apply Finset.sum_eq_zero; intro S₀ _
      apply Finset.sum_eq_zero; intro S₁ _
      by_contra hnz
      by_cases hr : S₀.card = S₁.card
      · by_cases ht : S₀ᶜ.card + S₁ᶜ.card = p
        · rw [dif_pos hr, dif_pos ht] at hnz
          have hsumβ : (∑ β : Equiv.Perm (Fin S₀.card), (Equiv.Perm.sign β : ℤ) *
              ∏ i : Fin S₀.card, P (sortedIdx S₀ i) (b' (sortedIdx S₁ (Fin.cast hr (β i))))) ≠ 0 :=
            fun h0 => hnz (by simp [h0])
          have hsumτ : (∑ τ : Equiv.Perm (Fin (S₀ᶜ.card + S₁ᶜ.card)), (Equiv.Perm.sign τ : ℤ) *
              (∏ i : Fin S₀ᶜ.card, f (sortedIdx S₀ᶜ i) (a' (Fin.cast ht (τ (Fin.castAdd _ i))))) *
              (∏ j : Fin S₁ᶜ.card, (Nat.choose (a' (Fin.cast ht (τ (Fin.natAdd _ j)))) (b' (sortedIdx _ j)) : ℤ))) ≠ 0 :=
            fun h0 => hnz (by simp [h0])
          rcases Finset.exists_ne_zero_of_sum_ne_zero hsumβ with ⟨β, _, hβ_nz⟩
          rcases Finset.exists_ne_zero_of_sum_ne_zero hsumτ with ⟨τ, _, hτ_nz⟩
          have hP_nz : ∀ i, P (sortedIdx S₀ i) (b' (sortedIdx S₁ (Fin.cast hr (β i)))) ≠ 0 :=
            fun i h0 => hβ_nz (by rw [Finset.prod_eq_zero (Finset.mem_univ i) h0, mul_zero])
          have hf_nz : ∀ i, f (sortedIdx S₀ᶜ i) (a' (Fin.cast ht (τ (Fin.castAdd _ i)))) ≠ 0 :=
            fun i h0 => hτ_nz (by rw [Finset.prod_eq_zero (Finset.mem_univ i) h0, mul_zero, zero_mul])
          have hrig := hrigid S₀ S₁ hr ht β τ hP_nz hf_nz
          exact hAB ⟨hrig.2.2.1, hrig.2.2.2.1⟩
        · rw [dif_neg ht, mul_zero] at hnz; exact hnz rfl
      · rw [dif_neg hr, mul_zero, zero_mul] at hnz; exact hnz rfl
  rw [hdouble]
  by_cases hAB : A' = A ∧ B' = B
  · rw [if_pos hAB, if_pos hAB, hε_sq]
  · rw [if_neg hAB, if_neg hAB, mul_zero]

/-- Complete Part (2) of Lemma 5.1 (Two-point surjectivity over `ℤ`). -/
private theorem twoPtFusion_surjective_Z (e g : ℕ) (A : StrictPart e) (B : StrictPart g) :
    let M : ℕ := e + g + Nat.sqrt (4 * e * g) + Nat.sqrt e + Nat.sqrt g
    ∃ c : ∀ h : Fin (M + 1), StrictPart h.1 → ℤ,
      ∀ (A' : StrictPart e) (B' : StrictPart g),
        ∑ h : Fin (M + 1), ∑ H : StrictPart h.1,
          c h H * twoPtFusionDef e g h.1 H B' A' =
            if A' = A ∧ B' = B then (1 : ℤ) else 0 := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact twoPtFusion_surjective_g_zero e A B
  · rcases Nat.eq_zero_or_pos e with rfl | he
    · exact twoPtFusion_surjective_e_zero g A B
    · exact twoPtFusion_surjective_pos he hg A B

end SimpleOmega94.CauchyClusterFusion

/-! ## Final Top-Level Solution Theorem (matching `SimpleOmega94.cauchy_cluster_fusion`) -/

open SimpleOmega94 SimpleOmega94.CauchyClusterFusion in
theorem solution :
    ∃ twoPtFusion : ∀ (e g h : ℕ), StrictPart h → StrictPart g → StrictPart e → ℤ,
      -- (1) Cluster fusion over every field `K`
      (∀ (K : Type) [Field K] {k s : ℕ} (blk : Fin k → Fin s) (α : Fin k → K)
          (_hα : ∀ i i' : Fin k, blk i = blk i' → i ≠ i' → α i ≠ α i')
          (h : Fin k → ℕ),
        ∃ (ε_perm : ℤ)
          (I_fusion : ∀ (j : Fin s) (e : ℕ),
            ((i : { i : Fin k // blk i = j }) → StrictPart (h i.1)) → StrictPart e → K),
          -- Sign of cluster-grouping permutation
          (ε_perm = 1 ∨ ε_perm = -1) ∧
          (Monotone blk → ε_perm = 1) ∧
          -- Singleton cluster at offset `0` is the identity map
          (∀ (j : Fin s) (i₀ : Fin k) (h_sing : ∀ i : Fin k, blk i = j ↔ i = i₀)
              (_hα₀ : α i₀ = 0) (e : ℕ)
              (I_j : (i : { i : Fin k // blk i = j }) → StrictPart (h i.1))
              (E : StrictPart e),
            I_fusion j e I_j E =
              if E.1 = (I_j ⟨i₀, (h_sing i₀).mpr rfl⟩).1 then 1 else 0) ∧
          -- Two-point cluster `{i₀ < i₁}` at offsets `(0, 1)` matches `Int.cast ∘ twoPtFusion`
          (∀ (j : Fin s) (i₀ i₁ : Fin k) (_hlt : i₀ < i₁)
              (h_pair : ∀ i : Fin k, blk i = j ↔ i = i₀ ∨ i = i₁)
              (_hα₀ : α i₀ = 0) (_hα₁ : α i₁ = 1) (e : ℕ)
              (I_j : (i : { i : Fin k // blk i = j }) → StrictPart (h i.1))
              (E : StrictPart e),
            I_fusion j e I_j E =
              (twoPtFusion e (h i₁) (h i₀)
                (I_j ⟨i₀, (h_pair i₀).mpr (Or.inl rfl)⟩)
                (I_j ⟨i₁, (h_pair i₁).mpr (Or.inr rfl)⟩) E : K)) ∧
          -- Exact rational, pointwise, and formal power-series Laurent expansion for every `p`
          (∀ (p : Fin s → K) (_hp : Function.Injective p),
            let Q : Polynomial K :=
              ∏ x ∈ Finset.univ.filter (fun x : Fin k × Fin k => x.1 < x.2 ∧ blk x.1 ≠ blk x.2),
                (Polynomial.C (p (blk x.1) - p (blk x.2)) +
                  Polynomial.C (α x.1 - α x.2) * Polynomial.X) ^ ((∑ i : Fin k, h i) / 2)
            Q.eval 0 ≠ 0 ∧
            (∀ w : K, Function.Injective (fun i : Fin k => p (blk i) + w * α i) →
              Q.eval w ≠ 0) ∧
            ∃ P : (∀ i : Fin k, StrictPart (h i)) → Polynomial K,
              ∀ I : ∀ i : Fin k, StrictPart (h i),
                (algebraMap (Polynomial K) (RatFunc K) (P I) =
                  algebraMap (Polynomial K) (RatFunc K) Q *
                    (RatFunc.X ^ ((∑ i : Fin k, h i) / 2)) *
                    pfaffianList
                      (cauchyPairEntry (fun i : Fin k =>
                        RatFunc.C (p (blk i)) + RatFunc.X * RatFunc.C (α i)))
                      (cauchyVerts I)) ∧
                (∀ w : K, Function.Injective (fun i : Fin k => p (blk i) + w * α i) →
                  (P I).eval w =
                    Q.eval w * w ^ ((∑ i : Fin k, h i) / 2) *
                      pfaffianList
                        (cauchyPairEntry (fun i : Fin k => p (blk i) + w * α i))
                        (cauchyVerts I)) ∧
                ((P I : PowerSeries K) =
                  (Q : PowerSeries K) *
                    PowerSeries.mk (fun n : ℕ =>
                      (ε_perm : K) *
                        ∑ e : Fin s → Fin (2 * n + 1),
                          if ∑ j : Fin s, (e j).1 = 2 * n then
                            ∑ E : ∀ j : Fin s, StrictPart (e j).1,
                              pfaffianList (cauchyPairEntry p) (cauchyVerts E) *
                                ∏ j : Fin s, I_fusion j (e j).1 (fun i => I i.1) (E j)
                          else 0)))) ∧
      -- (2) Two-point surjectivity over `ℤ`
      (∀ (e g : ℕ) (A : StrictPart e) (B : StrictPart g),
        let M : ℕ := e + g + Nat.sqrt (4 * e * g) + Nat.sqrt e + Nat.sqrt g
        ∃ c : ∀ h : Fin (M + 1), StrictPart h.1 → ℤ,
          ∀ (A' : StrictPart e) (B' : StrictPart g),
            ∑ h : Fin (M + 1), ∑ H : StrictPart h.1,
              c h H * twoPtFusion e g h.1 H B' A' =
                if A' = A ∧ B' = B then (1 : ℤ) else 0) :=
  ⟨twoPtFusionDef, fun K _ _ _ blk α hα h => cluster_fusion_part1 K blk α hα h,
    twoPtFusion_surjective_Z⟩
