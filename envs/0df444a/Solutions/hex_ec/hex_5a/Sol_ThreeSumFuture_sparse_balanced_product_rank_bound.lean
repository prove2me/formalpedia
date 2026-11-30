-- Prove2me | solution 1 for ThreeSumFuture.sparse_balanced_product_rank_bound
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T22:25:12.672206+00:00
-- url     : https://prove2.me/submissions/b93ba3b4-d162-49e4-a725-de98aa15ca04

import Theorems.hex_fc.hex_31.Thm_ThreeSumFuture_adaptive_cache_batch_obstruction
import Theorems.hex_40.hex_eb.Thm_ThreeSumFuture_balanced_product_stencil_layer_rank
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators

set_option maxHeartbeats 1500000

theorem solution {I E K : Type} [Fintype I] [DecidableEq I] [DecidableEq E] [Field K]
    (queries predecessors : Finset (I → ℕ))
    (hqueries : ∀ q ∈ queries, ∀ i, q i ≤ 2)
    (neighbors : predecessors → Finset queries)
    (hbelow : ∀ p : predecessors, ∀ q ∈ neighbors p, ∀ i, p.val i ≤ q.val i)
    (m t d D : ℕ)
    (hdegUpper : ∀ p : predecessors, (neighbors p).card ≤ D)
    (hdegLower : ∀ q : queries, d ≤ (Finset.univ.filter fun p : predecessors => q ∈ neighbors p).card)
    (hChoose : predecessors.card * (D.choose t * (queries.card - t).choose (m - t)) <
      queries.card.choose m) :
    ∃ batch : Finset queries, batch.card = m ∧
      ∀ (point : E → I → K) (stencil : (I → ℕ) → Finset E) (coeff : (I → ℕ) → E → K),
        (∀ q ∈ batch, ∀ a b : I → ℕ, (∀ i, a i ≤ 2) → (∀ i, b i ≤ 2) →
          (∑ i, a i) = (∑ i, q.val i) / 2 → (∑ i, b i) = ((∑ i, q.val i) + 1) / 2 →
          (∑ e ∈ stencil q.val, coeff q.val e * ∏ i, point e i ^ (a i + b i)) =
            if (fun i => a i + b i) = q.val then 1 else 0) →
        m * d ≤ (2 * Fintype.card I + 1) * (batch.biUnion fun q => stencil q.val).card * t := by
  classical
  have hChoose' : Fintype.card predecessors *
      (D.choose t * (Fintype.card queries - t).choose (m - t)) < (Fintype.card queries).choose m := by
    simpa only [Fintype.card_coe] using hChoose
  obtain ⟨batch, hb, hBound, _⟩ :=
    ThreeSumFuture.adaptive_cache_batch_obstruction neighbors m t D hdegUpper hChoose'
  refine ⟨batch,hb,?_⟩
  intro point stencil coeff hExact
  let present := (Finset.univ : Finset predecessors).filter fun p => (neighbors p ∩ batch).Nonempty
  let seen := present.image (fun p : predecessors => p.val)
  have hseen : seen.card = present.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hincidence :
      (∑ q ∈ batch, (Finset.univ.filter fun p : predecessors => q ∈ neighbors p).card) =
        ∑ p : predecessors, (neighbors p ∩ batch).card := by
    calc
      _ = ∑ q ∈ batch, ∑ p : predecessors, if q ∈ neighbors p then (1 : ℕ) else 0 := by
        simp_rw [Finset.sum_boole, Nat.cast_id]
      _ = ∑ p : predecessors, ∑ q ∈ batch, if q ∈ neighbors p then (1 : ℕ) else 0 :=
        Finset.sum_comm
      _ = _ := by
        simp_rw [Finset.sum_boole, Nat.cast_id]
        apply Finset.sum_congr rfl
        intro p _
        have heq : (batch.filter fun q => q ∈ neighbors p) = neighbors p ∩ batch := by
          ext q
          simp [and_comm]
        rw [heq]
  have hsumFilter :
      (∑ p ∈ present, (neighbors p ∩ batch).card) =
        ∑ p : predecessors, (neighbors p ∩ batch).card := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro p _ hnot
    apply Finset.card_eq_zero.mpr
    by_contra h
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.nonempty_iff_ne_empty.mpr h⟩)
  have hsize : m*d ≤ seen.card*t := by
    calc
      _ = ∑ _q ∈ batch, d := by simp [hb]
      _ ≤ ∑ q ∈ batch, (Finset.univ.filter fun p : predecessors => q ∈ neighbors p).card :=
        Finset.sum_le_sum (fun q _ => hdegLower q)
      _ = ∑ p ∈ present, (neighbors p ∩ batch).card := hincidence.trans hsumFilter.symm
      _ ≤ ∑ _p ∈ present, t := Finset.sum_le_sum (fun p _ => (hBound p).le)
      _ = _ := by simp [hseen]
  let queryWords := batch.image (fun q : queries => q.val)
  have unionWords : queryWords.biUnion stencil = batch.biUnion (fun q => stencil q.val) := by
    ext e
    constructor
    · intro he
      obtain ⟨q,hq,he⟩ := Finset.mem_biUnion.mp he
      obtain ⟨q',hq',rfl⟩ := Finset.mem_image.mp hq
      exact Finset.mem_biUnion.mpr ⟨q',hq',he⟩
    · intro he
      obtain ⟨q,hq,he⟩ := Finset.mem_biUnion.mp he
      exact Finset.mem_biUnion.mpr ⟨q.val,Finset.mem_image_of_mem _ hq,he⟩
  have hDown (p : I → ℕ) (hp : p ∈ seen) : ∃ q ∈ queryWords, ∀ i, p i ≤ q i := by
    obtain ⟨p',hp',rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨q,hq⟩ := (Finset.mem_filter.mp hp').2
    obtain ⟨hn,hb⟩ := Finset.mem_inter.mp hq
    exact ⟨q.val, Finset.mem_image_of_mem _ hb, hbelow p' q hn⟩
  have hQueryWords (q : I → ℕ) (hq : q ∈ queryWords) (i : I) : q i ≤ 2 := by
    obtain ⟨q',_,rfl⟩ := Finset.mem_image.mp hq
    exact hqueries q'.val q'.property i
  have hExactWords (q : I → ℕ) (hq : q ∈ queryWords) (a b : I → ℕ)
      (ha : ∀ i, a i ≤ 2) (hb : ∀ i, b i ≤ 2)
      (hA : (∑ i, a i) = (∑ i, q i) / 2) (hB : (∑ i,b i) = ((∑ i, q i) + 1) / 2) :
      (∑ e ∈ stencil q, coeff q e * ∏ i, point e i ^ (a i + b i)) =
        if (fun i => a i+b i) = q then 1 else 0 := by
    obtain ⟨q',hq',rfl⟩ := Finset.mem_image.mp hq
    exact hExact q' hq' a b ha hb hA hB
  let degree : (I → ℕ) → ℕ := fun r => ∑ i, r i
  let layers := Finset.range (2 * Fintype.card I + 1)
  have hdeg (r : I → ℕ) (hr : r ∈ seen) : degree r ∈ layers := by
    obtain ⟨q,hq,hrq⟩ := hDown r hr
    have hle : degree r ≤ 2 * Fintype.card I := by
      calc
        _ ≤ ∑ _i : I, (2:ℕ) := Finset.sum_le_sum
          (fun i _ => (hrq i).trans (hQueryWords q hq i))
        _ = _ := by simp [Nat.mul_comm]
    exact Finset.mem_range.mpr (by omega)
  have howMany (k : ℕ) :
      (seen.filter fun r => degree r = k).card ≤ (batch.biUnion fun q => stencil q.val).card := by
    have hcase := ThreeSumFuture.balanced_product_stencil_layer_rank point queryWords
      (seen.filter fun r => degree r = k) stencil coeff k hQueryWords
      (fun r hr => (Finset.mem_filter.mp hr).2)
      (fun r hr => hDown r (Finset.mem_filter.mp hr).1) hExactWords
    rwa [unionWords] at hcase
  have hSizeBound : seen.card ≤ (2 * Fintype.card I + 1) *
      (batch.biUnion fun q => stencil q.val).card := by
    calc
      seen.card = ∑ k ∈ layers, (seen.filter fun r => degree r = k).card :=
        Finset.card_eq_sum_card_fiberwise hdeg
      _ ≤ ∑ _k ∈ layers, (batch.biUnion fun q => stencil q.val).card :=
        Finset.sum_le_sum (fun k _ => howMany k)
      _ = _ := by simp [layers]
  exact hsize.trans (Nat.mul_le_mul_right t hSizeBound)

