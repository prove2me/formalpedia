-- Prove2me | solution 1 for GirthBethe.Sharp.anariRezaei_subset_formula
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:18:17.76607+00:00
-- url     : https://prove2.me/submissions/85f7f470-7be1-43d9-ab33-f0319c39b6af

import Mathlib
import Definitions.hex_52.hex_e2.Def_GirthBethe_Sharp_LocalFunctionals

open Finset GirthBethe.Sharp

namespace GBx_LOC

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- the set of coordinates placed after `i` by the ordering `π` -/
def afterSet (π : Fin (Fintype.card ι) ≃ ι) (i : ι) : Finset ι :=
  univ.filter (fun j => π.symm i < π.symm j)

lemma afterSet_eq_map (π : Fin (Fintype.card ι) ≃ ι) (i : ι) :
    afterSet π i = (Ioi (π.symm i)).map π.toEmbedding := by
  ext j
  simp only [afterSet, mem_filter, mem_univ, true_and, mem_map, mem_Ioi,
    Equiv.coe_toEmbedding]
  constructor
  · intro h; exact ⟨π.symm j, h, by simp⟩
  · rintro ⟨r, hr, rfl⟩; simpa using hr

lemma suffixMass_eq (q : ι → ℝ) (π : Fin (Fintype.card ι) ≃ ι) (t : Fin (Fintype.card ι)) :
    suffixMass q π t = q (π t) + ∑ j ∈ afterSet π (π t), q j := by
  rw [afterSet_eq_map, sum_map]
  simp only [Equiv.symm_apply_apply, Equiv.coe_toEmbedding]
  unfold suffixMass
  have : (univ.filter fun r : Fin (Fintype.card ι) => t ≤ r) = insert t (Ioi t) := by
    ext r; simp [le_iff_eq_or_lt, eq_comm]
  rw [this, sum_insert (by simp)]

lemma sum_suffix (q : ι → ℝ) (π : Fin (Fintype.card ι) ≃ ι) :
    ∑ t, q (π t) * Real.log (suffixMass q π t) =
      ∑ i, q i * Real.log (q i + ∑ j ∈ afterSet π i, q j) := by
  rw [← Equiv.sum_comp π (fun i => q i * Real.log (q i + ∑ j ∈ afterSet π i, q j))]
  refine sum_congr rfl fun t _ => ?_
  rw [suffixMass_eq]

lemma afterSet_mem (π : Fin (Fintype.card ι) ≃ ι) (i : ι) :
    afterSet π i ∈ (univ.erase i).powerset := by
  rw [mem_powerset]; intro j hj
  simp only [afterSet, mem_filter, mem_univ, true_and] at hj
  simp only [mem_erase, mem_univ, and_true]
  rintro rfl; exact lt_irrefl _ hj

lemma card_afterSet (π : Fin (Fintype.card ι) ≃ ι) (i : ι) :
    (afterSet π i).card = Fintype.card ι - 1 - (π.symm i : ℕ) := by
  rw [afterSet_eq_map, card_map, Fin.card_Ioi]

/-- fibers of `π ↦ π.symm i` all have size `(d-1)!` -/
lemma card_fiber_pos (i : ι) (p : Fin (Fintype.card ι)) :
    (univ.filter (fun π : Fin (Fintype.card ι) ≃ ι => π.symm i = p)).card =
      (Fintype.card ι - 1).factorial := by
  have hsym : ∀ p p' : Fin (Fintype.card ι), (univ.filter (fun π : Fin (Fintype.card ι) ≃ ι => π.symm i = p)).card ≤
      (univ.filter (fun π : Fin (Fintype.card ι) ≃ ι => π.symm i = p')).card := by
    intro p p'
    refine card_le_card_of_injOn (fun π => (Equiv.swap p p').trans π) ?_ ?_
    · intro π hπ
      simp only [coe_filter, Set.mem_setOf_eq, mem_filter, mem_univ, true_and] at hπ ⊢
      simp [Equiv.symm_trans_apply, hπ]
    · intro π _ π' _ h
      simp only at h
      ext r
      have := congrArg (fun σ : Fin (Fintype.card ι) ≃ ι => σ (Equiv.swap p p' r)) h
      simpa using this
  have hall : ∀ p p' : Fin (Fintype.card ι), (univ.filter (fun π : Fin (Fintype.card ι) ≃ ι => π.symm i = p)).card =
      (univ.filter (fun π : Fin (Fintype.card ι) ≃ ι => π.symm i = p')).card :=
    fun p p' => le_antisymm (hsym p p') (hsym p' p)
  have htot : (univ : Finset (Fin (Fintype.card ι) ≃ ι)).card =
      ∑ p' : Fin (Fintype.card ι), (univ.filter (fun π : Fin (Fintype.card ι) ≃ ι => π.symm i = p')).card :=
    card_eq_sum_card_fiberwise (f := fun π : Fin (Fintype.card ι) ≃ ι => π.symm i) (fun _ _ => mem_univ _)
  rw [card_univ, Fintype.card_equiv (Fintype.equivFin ι).symm, Fintype.card_fin] at htot
  simp_rw [hall _ p] at htot
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at htot
  have hd1 : 1 ≤ Fintype.card ι := Fin.pos p
  have : (Fintype.card ι).factorial = Fintype.card ι * (Fintype.card ι - 1).factorial := by
    conv_lhs => rw [← Nat.sub_add_cancel hd1]
    rw [Nat.factorial_succ, Nat.sub_add_cancel hd1]
  rw [this] at htot
  exact (Nat.eq_of_mul_eq_mul_left hd1 htot).symm


/-- number of orderings with a given after-set of `i` -/
def cnt (i : ι) (T : Finset ι) : ℕ :=
  (univ.filter (fun π : Fin (Fintype.card ι) ≃ ι => afterSet π i = T)).card

lemma afterSet_trans (π : Fin (Fintype.card ι) ≃ ι) (σ : Equiv.Perm ι) (i : ι) (hσ : σ i = i) :
    afterSet (π.trans σ) i = (afterSet π i).map σ.toEmbedding := by
  have hσ' : σ.symm i = i := by rw [Equiv.symm_apply_eq]; exact hσ.symm
  ext j
  simp only [afterSet, mem_filter, mem_univ, true_and, mem_map, Equiv.coe_toEmbedding,
    Equiv.symm_trans_apply, hσ']
  constructor
  · intro h; exact ⟨σ.symm j, h, by simp⟩
  · rintro ⟨r, hr, rfl⟩; simpa using hr

lemma cnt_le_map (i : ι) (T : Finset ι) (σ : Equiv.Perm ι) (hσ : σ i = i) :
    cnt i T ≤ cnt i (T.map σ.toEmbedding) := by
  unfold cnt
  refine card_le_card_of_injOn (fun π => π.trans σ) ?_ ?_
  · intro π hπ
    simp only [coe_filter, Set.mem_setOf_eq, mem_filter, mem_univ, true_and] at hπ ⊢
    rw [afterSet_trans π σ i hσ, hπ]
  · intro π _ π' _ h
    simp only at h
    ext r
    have := congrArg (fun τ : Fin (Fintype.card ι) ≃ ι => σ.symm (τ r)) h
    simpa using this

lemma exists_perm_fix (i : ι) (T T' : Finset ι) (hT : i ∉ T) (hT' : i ∉ T')
    (h : T.card = T'.card) : ∃ σ : Equiv.Perm ι, σ i = i ∧ T.map σ.toEmbedding = T' := by
  let e := T.equivOfCardEq h
  let f : Option T → ι := fun o => o.elim i (fun t => (t : ι))
  let g : Option T → ι := fun o => o.elim i (fun t => ((e t : T') : ι))
  have hf : Function.Injective f := by
    rintro (_ | ⟨a, ha⟩) (_ | ⟨b, hb⟩) hab <;> simp only [f, Option.elim] at hab
    · rfl
    · exact absurd (hab ▸ hb) hT
    · exact absurd (hab ▸ ha) hT
    · simp [hab]
  have hg : Function.Injective g := by
    rintro (_ | a) (_ | b) hab <;> simp only [g, Option.elim] at hab
    · rfl
    · exact absurd (hab ▸ (e b).2) hT'
    · exact absurd (hab.symm ▸ (e a).2) hT'
    · have := e.injective (Subtype.ext hab); simp [this]
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  refine ⟨σ, hσ none, Finset.eq_of_subset_of_card_le (fun b hb => ?_) (by simp [h])⟩
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hb
  have := hσ (some ⟨a, ha⟩)
  simp only [f, g, Option.elim] at this
  simp only [Equiv.coe_toEmbedding, this]
  exact (e ⟨a, ha⟩).2

lemma cnt_eq_of_card (i : ι) (T T' : Finset ι) (hT : i ∉ T) (hT' : i ∉ T')
    (h : T.card = T'.card) : cnt i T = cnt i T' := by
  obtain ⟨σ, hσi, hσT⟩ := exists_perm_fix i T T' hT hT' h
  apply le_antisymm
  · have := cnt_le_map i T σ hσi; rwa [hσT] at this
  · have hσi' : σ.symm i = i := by rw [Equiv.symm_apply_eq]; exact hσi.symm
    have := cnt_le_map i T' σ.symm hσi'
    have hb : T'.map σ.symm.toEmbedding = T := by
      rw [← hσT, map_map]
      ext x; simp
    rwa [hb] at this

lemma cnt_eq (i : ι) (T : Finset ι) (hT : T ∈ (univ.erase i).powerset) :
    cnt i T = T.card.factorial * (Fintype.card ι - 1 - T.card).factorial := by
  rw [mem_powerset] at hT
  have hiT : i ∉ T := fun h => by simpa using hT h
  set k := T.card with hk
  have hcard_erase : (univ.erase i).card = Fintype.card ι - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ]
  have hkle : k ≤ Fintype.card ι - 1 := hcard_erase ▸ card_le_card hT
  have hd1 : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  -- sum over subsets of size k
  have hsum : ∑ T' ∈ (univ.erase i).powersetCard k, cnt i T' =
      (univ.filter (fun π : Fin (Fintype.card ι) ≃ ι =>
        afterSet π i ∈ (univ.erase i).powersetCard k)).card := by
    unfold cnt
    rw [card_eq_sum_card_fiberwise (f := fun π : Fin (Fintype.card ι) ≃ ι => afterSet π i)
      (t := (univ.erase i).powersetCard k)]
    · refine sum_congr rfl fun T' _ => ?_
      congr 1; ext π; simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro rfl; exact ⟨by assumption, rfl⟩
      · exact fun h => h.2
    · intro π hπ; exact (mem_filter.mp hπ).2
  have hfilt : (univ.filter (fun π : Fin (Fintype.card ι) ≃ ι =>
        afterSet π i ∈ (univ.erase i).powersetCard k)) =
      univ.filter (fun π : Fin (Fintype.card ι) ≃ ι =>
        π.symm i = ⟨Fintype.card ι - 1 - k, by omega⟩) := by
    ext π
    simp only [mem_filter, mem_univ, true_and, mem_powersetCard, card_afterSet]
    have hmem := afterSet_mem π i
    rw [mem_powerset] at hmem
    have hlt := (π.symm i).isLt
    constructor
    · rintro ⟨-, h⟩; ext; simp only; omega
    · intro h; refine ⟨hmem, ?_⟩; rw [h]; simp only; omega
  rw [hfilt, card_fiber_pos] at hsum
  have hconst : ∀ T' ∈ (univ.erase i).powersetCard k, cnt i T' = cnt i T := by
    intro T' hT'
    rw [mem_powersetCard] at hT'
    exact cnt_eq_of_card i T' T (fun h => by simpa using hT'.1 h) hiT (by rw [hT'.2])
  rw [sum_congr rfl hconst, sum_const, card_powersetCard, hcard_erase, smul_eq_mul] at hsum
  have key := Nat.choose_mul_factorial_mul_factorial hkle
  have hpos : 0 < (Fintype.card ι - 1).choose k := Nat.choose_pos hkle
  have : (Fintype.card ι - 1).choose k * cnt i T =
      (Fintype.card ι - 1).choose k * (k.factorial * (Fintype.card ι - 1 - k).factorial) := by
    rw [hsum, ← key]; ring
  exact Nat.eq_of_mul_eq_mul_left hpos this

lemma sum_perm_eq (i : ι) (g : Finset ι → ℝ) :
    ∑ π : Fin (Fintype.card ι) ≃ ι, g (afterSet π i) =
      ∑ T ∈ (univ.erase i).powerset,
        ((T.card.factorial * (Fintype.card ι - 1 - T.card).factorial : ℕ) : ℝ) * g T := by
  rw [← sum_fiberwise_of_maps_to (g := fun π : Fin (Fintype.card ι) ≃ ι => afterSet π i)
    (t := (univ.erase i).powerset) (fun π _ => afterSet_mem π i)]
  refine sum_congr rfl fun T hT => ?_
  rw [← cnt_eq i T hT]
  unfold cnt
  rw [sum_congr rfl (fun π hπ => by rw [(mem_filter.mp hπ).2]), sum_const, nsmul_eq_mul]

end GBx_LOC

theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℝ) :
    anariRezaei q = ∑ i, q i * ∑ T ∈ (univ.erase i).powerset,
      ((T.card.factorial * (Fintype.card ι - 1 - T.card).factorial : ℕ) /
        ((Fintype.card ι).factorial : ℕ) : ℝ) * Real.log (q i + ∑ j ∈ T, q j) +
      compEntropy q := by
  unfold anariRezaei
  congr 1
  rw [Fintype.card_equiv (Fintype.equivFin ι).symm, Fintype.card_fin]
  simp_rw [GBx_LOC.sum_suffix]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum, GBx_LOC.sum_perm_eq i (fun T => Real.log (q i + ∑ j ∈ T, q j)), mul_sum, mul_sum,
    mul_sum]
  refine sum_congr rfl fun T _ => ?_
  rw [div_eq_mul_inv]; push_cast; ring
