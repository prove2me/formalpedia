-- Prove2me | solution 1 for ThreeSumFuture.common_nested_representation_tags
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T01:21:01.730162+00:00
-- url     : https://prove2.me/submissions/8f9f23a3-b1c6-4921-82d4-d92e56c7982c

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

public section
open scoped BigOperators

theorem solution {A Q T : Type} [Fintype A] [Fintype Q] [Fintype T]
    [DecidableEq A] (neighbors : Q → Finset A) (bins : Q → ℕ)
    (label : ∀ q, T → Fin (bins q)) (width : Q → ℕ) (cap : ℕ)
    (hwidth : ∀ q j, ∃ labels : Finset T, labels.card ≤ width q ∧
      ∀ x, label q x = j → x ∈ labels)
    (hbudget : (∑ q, bins q * ((neighbors q).card.choose cap *
      (width q ^ cap * Fintype.card T ^ (Fintype.card A - cap)))) <
      Fintype.card T ^ Fintype.card A) :
    ∃ assign : A → T, ∀ q j,
      ((neighbors q).filter (fun a => label q (assign a) = j)).card < cap := by
  classical
  let choices (q : Q) := (neighbors q).powersetCard cap
  let badFor (q : Q) (j : Fin (bins q)) (s : Finset A) : Finset (A → T) :=
    Finset.univ.filter fun a => ∀ i ∈ s, label q (a i) = j
  let badAt (q : Q) (j : Fin (bins q)) := (choices q).biUnion (badFor q j)
  let badQ (q : Q) := Finset.univ.biUnion (badAt q)
  let bad := (Finset.univ : Finset Q).biUnion badQ
  have hbadFor (q : Q) (j : Fin (bins q)) (s : Finset A) (hs : s.card = cap) :
      (badFor q j s).card ≤ width q ^ cap * Fintype.card T ^ (Fintype.card A - cap) := by
    obtain ⟨labels, hl, hlabels⟩ := hwidth q j
    let complement : Finset A := Finset.univ \ s
    let out (a : ↥(badFor q j s)) : (s → labels) × (complement → T) :=
      (fun i => ⟨a.val i.val, hlabels _ ((Finset.mem_filter.mp a.property).2 i.val i.property)⟩,
        fun i => a.val i.val)
    have hout : Function.Injective out := by
      intro a b h
      apply Subtype.ext
      funext i
      by_cases hi : i ∈ s
      · exact congrArg (fun r : (s → labels) × (complement → T) =>
          (r.1 ⟨i, hi⟩).val) h
      · have hmem : i ∈ complement := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩
        exact congrArg (fun r : (s → labels) × (complement → T) =>
          r.2 ⟨i, hmem⟩) h
    have hc := Fintype.card_le_of_injective out hout
    simp only [complement, Fintype.card_coe, Fintype.card_prod, Fintype.card_fun,
      Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ, hs] at hc
    exact hc.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hl _))
  have hAt (q : Q) (j : Fin (bins q)) : (badAt q j).card ≤ (neighbors q).card.choose cap *
      (width q ^ cap * Fintype.card T ^ (Fintype.card A-cap)) := by
    calc
      _ ≤ ∑ s ∈ choices q, (badFor q j s).card := Finset.card_biUnion_le
      _ ≤ ∑ _s ∈ choices q, width q ^ cap * Fintype.card T ^ (Fintype.card A-cap) := by
        apply Finset.sum_le_sum
        intro s hs
        exact hbadFor q j s (Finset.mem_powersetCard.mp hs).2
      _ = _ := by simp [choices]
  have hQ (q : Q) : (badQ q).card ≤ bins q * ((neighbors q).card.choose cap *
      (width q ^ cap * Fintype.card T ^ (Fintype.card A-cap))) := by
    calc
      _ ≤ ∑ j : Fin (bins q), (badAt q j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin (bins q), (neighbors q).card.choose cap *
          (width q ^ cap * Fintype.card T ^ (Fintype.card A-cap)) := Finset.sum_le_sum fun j _ => hAt q j
      _ = _ := by simp
  have hstrict : bad.card < Fintype.card (A → T) := by
    rw [Fintype.card_fun]
    exact (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun q _ => hQ q)).trans_lt hbudget
  have hs : bad.card < (Finset.univ : Finset (A → T)).card := by
    simpa only [Finset.card_univ] using hstrict
  obtain ⟨assign, _, hassign⟩ := Finset.exists_mem_notMem_of_card_lt_card hs
  refine ⟨assign, ?_⟩
  intro q j
  by_contra! h
  obtain ⟨s, hs, hcard⟩ := Finset.exists_subset_card_eq h
  have hchoice : s ∈ choices q := Finset.mem_powersetCard.mpr
    ⟨hs.trans (Finset.filter_subset _ _), hcard⟩
  apply hassign
  refine Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _, Finset.mem_biUnion.mpr
    ⟨j, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨s, hchoice, ?_⟩⟩⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => (Finset.mem_filter.mp (hs hi)).2⟩
