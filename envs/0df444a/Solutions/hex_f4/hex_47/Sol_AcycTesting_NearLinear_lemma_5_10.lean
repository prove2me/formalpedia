-- Prove2me | solution 1 for AcycTesting.NearLinear.lemma_5_10
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T10:52:00.137187+00:00
-- url     : https://prove2.me/submissions/fbc7345f-c2c4-4679-a476-4974bbca816b

import Mathlib
import Definitions.hex_0c.hex_51.Def_AcycTesting_NearLinear_Digraphs

set_option autoImplicit false

namespace AcycTesting.NearLinear

open Finset

lemma prod_split {V : Type*} [Fintype V] [DecidableEq V] (u v : V) (huv : u ≠ v) (f : V → ℕ) :
    ∏ w, f w = f u * (f v * ∏ w ∈ ((univ : Finset V).erase u).erase v, f w) := by
  rw [mul_prod_erase _ f (mem_erase.2 ⟨huv.symm, mem_univ v⟩), mul_prod_erase _ f (mem_univ u)]

lemma count_pair {V : Type*} [Fintype V] [DecidableEq V] (t : ℕ) (u v : V) (huv : u ≠ v)
    (i j : Fin t) :
    t ^ 2 * ∑ c : V → Fin t, ((if c u = i then 1 else 0) * (if c v = j then 1 else 0) : ℕ)
      = t ^ Fintype.card V := by
  let h : V → Fin t → ℕ := fun w k =>
    (if w = u then (if k = i then 1 else 0) else 1) * (if w = v then (if k = j then 1 else 0) else 1)
  have h1 : ∀ c : V → Fin t, ((if c u = i then 1 else 0) * (if c v = j then 1 else 0) : ℕ)
      = ∏ w, h w (c w) := by
    intro c
    simp only [h, prod_mul_distrib]
    rw [prod_ite_eq' univ u (fun w => if c w = i then 1 else 0),
      prod_ite_eq' univ v (fun w => if c w = j then 1 else 0)]
    simp
  have h2 : ∑ c : V → Fin t, ∏ w, h w (c w) = ∏ w, ∑ k, h w k := (Fintype.prod_sum h).symm
  have hs : ∀ w, ∑ k, h w k = if w = u then 1 else if w = v then 1 else t := by
    intro w
    by_cases hwu : w = u
    · subst hwu; simp [h, huv]
    · by_cases hwv : w = v
      · subst hwv; simp [h, hwu]
      · simp [h, hwu, hwv]
  simp_rw [h1]
  rw [h2]
  have e1 := prod_split u v huv (fun w => ∑ k, h w k)
  have e2 := prod_split u v huv (fun _ => t)
  have hrest : ∏ w ∈ ((univ : Finset V).erase u).erase v, ∑ k, h w k
      = ∏ w ∈ ((univ : Finset V).erase u).erase v, t := by
    apply prod_congr rfl
    intro w hw
    rw [mem_erase, mem_erase] at hw
    rw [hs, if_neg hw.2.1, if_neg hw.1]
  rw [e1, hs u, hs v, if_pos rfl, if_neg huv.symm, if_pos rfl, hrest]
  have : t ^ Fintype.card V = ∏ _w : V, t := by simp
  rw [this, e2]; ring

lemma sum_pair {V : Type*} [Fintype V] [DecidableEq V] (t : ℕ) (u v : V) (huv : u ≠ v)
    (g : Fin t → Fin t → ℕ) :
    t ^ 2 * ∑ c : V → Fin t, g (c u) (c v) = t ^ Fintype.card V * ∑ i, ∑ j, g i j := by
  have hexp : ∀ c : V → Fin t, g (c u) (c v) =
      ∑ i, ∑ j, ((if c u = i then 1 else 0) * (if c v = j then 1 else 0) : ℕ) * g i j := by
    intro c
    simp [ite_mul, Finset.sum_ite_eq]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]
  apply sum_congr rfl; intro i _
  rw [Finset.sum_comm]
  apply sum_congr rfl; intro j _
  rw [← count_pair t u v huv i j, Finset.mul_sum, Finset.sum_mul]
  apply sum_congr rfl; intro c _
  ring

variable {V : Type*}

lemma acyclic_of_rank {X : Type*} (H : OutGraph X) (r : X → ℕ)
    (hr : ∀ x y, Adj H x y → r x < r y) : IsAcyclic H := by
  intro v hv
  have : ∀ a b, Relation.TransGen (Adj H) a b → r a < r b := by
    intro a b hab
    induction hab with
    | single h => exact hr _ _ h
    | tail _ h ih => exact lt_trans ih (hr _ _ h)
  exact lt_irrefl _ (this v v hv)

lemma rank_of_acyclic {X : Type*} [Fintype X] (H : OutGraph X) (hH : IsAcyclic H) :
    ∃ r : X → ℕ, ∀ x y, Adj H x y → r x < r y := by
  classical
  refine ⟨fun x => (univ.filter (fun y => Relation.TransGen (Adj H) y x)).card, ?_⟩
  intro x y hxy
  apply card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨x, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]; exact Relation.TransGen.single hxy
    · simp only [mem_filter, mem_univ, true_and]; exact hH x
  · intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz ⊢
    exact Relation.TransGen.tail hz hxy

lemma fas_le [Fintype V] [DecidableEq V] (G : OutGraph V) (F : Finset (V × V))
    (hF : IsAcyclic (deleteArcs G F)) : fas G ≤ F.card :=
  Nat.sInf_le ⟨F, rfl, hF⟩

lemma fas_spec [Fintype V] [DecidableEq V] (G : OutGraph V) :
    ∃ F : Finset (V × V), F.card = fas G ∧ IsAcyclic (deleteArcs G F) := by
  have hne : ({k : ℕ | ∃ F : Finset (V × V), F.card = k ∧ IsAcyclic (deleteArcs G F)}).Nonempty := by
    refine ⟨(univ : Finset (V × V)).card, univ, rfl, ?_⟩
    apply acyclic_of_rank _ (fun _ => 0)
    intro x y hxy
    simp [Adj, deleteArcs] at hxy
  exact Nat.sInf_mem hne

lemma fas_lower [Fintype V] [DecidableEq V] (G : OutGraph V) (hG : IsLoopless G) (t : ℕ)
    (ht : 1 ≤ t) (F' : Finset ((V × Fin t) × (V × Fin t)))
    (hF' : IsAcyclic (deleteArcs (blowUp G t) F')) : t ^ 2 * fas G ≤ F'.card := by
  obtain ⟨π, hπ⟩ := rank_of_acyclic _ hF'
  have hP : ∀ x y, y ∈ blowUp G t x → π y ≤ π x → (x, y) ∈ F' := by
    intro x y hy hle
    by_contra hn
    have : Adj (deleteArcs (blowUp G t) F') x y := by
      simp only [Adj, deleteArcs, mem_filter]; exact ⟨hy, hn⟩
    exact absurd (hπ _ _ this) (not_lt.2 hle)
  let E : Finset (V × V) := univ.filter (fun p => p.2 ∈ G p.1)
  let g : V × V → Fin t → Fin t → ℕ := fun p i j => if π (p.2, j) ≤ π (p.1, i) then 1 else 0
  let Fc : (V → Fin t) → Finset (V × V) := fun c =>
    E.filter (fun p => π (p.2, c p.2) ≤ π (p.1, c p.1))
  have hFc : ∀ c, fas G ≤ (Fc c).card := by
    intro c
    apply fas_le
    apply acyclic_of_rank _ (fun w => π (w, c w))
    intro a b hab
    simp only [Adj, deleteArcs, mem_filter, Fc, E, mem_univ, true_and, not_and] at hab
    exact not_le.1 (hab.2 hab.1)
  have hcard : ∀ c, (Fc c).card = ∑ p ∈ E, g p (c p.1) (c p.2) := by
    intro c; simp only [Fc, g]; rw [card_filter]
  have hsum1 : t ^ Fintype.card V * fas G ≤ ∑ c : V → Fin t, (Fc c).card := by
    have : ∑ _c : V → Fin t, fas G = t ^ Fintype.card V * fas G := by
      simp
    rw [← this]; exact sum_le_sum (fun c _ => hFc c)
  have hsum2 : t ^ 2 * ∑ c : V → Fin t, (Fc c).card
      = t ^ Fintype.card V * ∑ p ∈ E, ∑ i, ∑ j, g p i j := by
    simp_rw [hcard]
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    apply sum_congr rfl
    intro p hp
    have hne : p.1 ≠ p.2 := by
      intro h; simp only [E, mem_filter, mem_univ, true_and] at hp; rw [h] at hp; exact hG _ hp
    exact sum_pair t p.1 p.2 hne (g p)
  have hsum3 : ∑ p ∈ E, ∑ i, ∑ j, g p i j ≤ F'.card := by
    let S : Finset ((V × V) × (Fin t × Fin t)) :=
      (E ×ˢ univ).filter (fun q => π (q.1.2, q.2.2) ≤ π (q.1.1, q.2.1))
    have hS : ∑ p ∈ E, ∑ i, ∑ j, g p i j = S.card := by
      simp only [S, card_filter, sum_product, g]
      apply sum_congr rfl; intro p _
      rw [Fintype.sum_prod_type]
    rw [hS]
    apply card_le_card_of_injOn (fun q => ((q.1.1, q.2.1), (q.1.2, q.2.2)))
    · intro q hq
      simp only [S, mem_filter, mem_product, E, mem_univ, true_and, and_true, coe_filter,
        Set.mem_ofPred_eq] at hq
      simp only [mem_coe]
      apply hP
      · simp only [blowUp, mem_product, mem_univ, and_true]; exact hq.1
      · exact hq.2
    · intro q _ q' _ h
      simp only [Prod.mk.injEq] at h
      ext <;> simp [h]
  have hpos : 0 < t ^ Fintype.card V := pow_pos (by omega) _
  have : t ^ Fintype.card V * (t ^ 2 * fas G) ≤ t ^ Fintype.card V * F'.card := by
    calc t ^ Fintype.card V * (t ^ 2 * fas G) = t ^ 2 * (t ^ Fintype.card V * fas G) := by ring
      _ ≤ t ^ 2 * ∑ c : V → Fin t, (Fc c).card := Nat.mul_le_mul_left _ hsum1
      _ = t ^ Fintype.card V * ∑ p ∈ E, ∑ i, ∑ j, g p i j := hsum2
      _ ≤ t ^ Fintype.card V * F'.card := Nat.mul_le_mul_left _ hsum3
  exact Nat.le_of_mul_le_mul_left this hpos

lemma fas_upper [Fintype V] [DecidableEq V] (G : OutGraph V) (t : ℕ) :
    fas (blowUp G t) ≤ t ^ 2 * fas G := by
  obtain ⟨F, hFc, hF⟩ := fas_spec G
  let F'' : Finset ((V × Fin t) × (V × Fin t)) :=
    (F ×ˢ (univ : Finset (Fin t × Fin t))).image (fun q => ((q.1.1, q.2.1), (q.1.2, q.2.2)))
  have hcard : F''.card = t ^ 2 * fas G := by
    rw [card_image_of_injective, card_product, hFc]
    · simp [Fintype.card_prod]; ring
    · intro q q' h
      simp only [Prod.mk.injEq] at h
      ext <;> simp [h]
  rw [← hcard]
  apply fas_le
  intro v hv
  have hproj : ∀ x y, Adj (deleteArcs (blowUp G t) F'') x y → Adj (deleteArcs G F) x.1 y.1 := by
    intro x y hxy
    simp only [Adj, deleteArcs, mem_filter, blowUp, mem_product, mem_univ, and_true] at hxy ⊢
    refine ⟨hxy.1, fun hmem => hxy.2 ?_⟩
    simp only [F'', mem_image, mem_product, mem_univ, and_true]
    exact ⟨((x.1, y.1), (x.2, y.2)), hmem, rfl⟩
  exact hF v.1 (Relation.TransGen.lift Prod.fst (fun a b h => hproj a b h) v v hv)

theorem lemma_5_10' {V : Type*} [Fintype V] [DecidableEq V] (G : OutGraph V)
    (hG : IsLoopless G) (t : ℕ) (ht : 1 ≤ t) :
    IsLoopless (blowUp G t) ∧
      Fintype.card (V × Fin t) = t * Fintype.card V ∧
      (∀ (u : V) (i : Fin t), outdeg (blowUp G t) (u, i) = t * outdeg G u ∧
        indeg (blowUp G t) (u, i) = t * indeg G u) ∧
      fas (blowUp G t) = t ^ 2 * fas G ∧
      ∃ sim : Finset V → Finset (V × Fin t),
        ∀ (H : OutGraph V) (u : V) (i : Fin t), blowUp H t (u, i) = sim (H u) := by
  refine ⟨?_, ?_, ?_, ?_, ⟨fun S => S ×ˢ univ, fun H u i => rfl⟩⟩
  · intro p hp
    simp only [blowUp, mem_product, mem_univ, and_true] at hp
    exact hG _ hp
  · simp [Fintype.card_prod, mul_comm]
  · intro u i
    constructor
    · simp [outdeg, blowUp, card_product, mul_comm]
    · unfold indeg
      have : (univ.filter (fun q : V × Fin t => (u, i) ∈ blowUp G t q))
          = (univ.filter (fun w => u ∈ G w)) ×ˢ (univ : Finset (Fin t)) := by
        ext q; simp [blowUp]
      rw [this, card_product]; simp [mul_comm]
  · obtain ⟨F', hF'c, hF'⟩ := fas_spec (blowUp G t)
    have := fas_lower G hG t ht F' hF'
    exact le_antisymm (fas_upper G t) (hF'c ▸ this)

end AcycTesting.NearLinear

open AcycTesting.NearLinear in
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : OutGraph V)
    (hG : IsLoopless G) (t : ℕ) (ht : 1 ≤ t) :
    IsLoopless (blowUp G t) ∧
      Fintype.card (V × Fin t) = t * Fintype.card V ∧
      (∀ (u : V) (i : Fin t), outdeg (blowUp G t) (u, i) = t * outdeg G u ∧
        indeg (blowUp G t) (u, i) = t * indeg G u) ∧
      fas (blowUp G t) = t ^ 2 * fas G ∧
      ∃ sim : Finset V → Finset (V × Fin t),
        ∀ (H : OutGraph V) (u : V) (i : Fin t), blowUp H t (u, i) = sim (H u) :=
  lemma_5_10' G hG t ht

#print axioms solution
