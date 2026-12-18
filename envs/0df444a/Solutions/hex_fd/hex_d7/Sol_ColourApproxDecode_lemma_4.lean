-- Prove2me | solution 1 for ColourApproxDecode.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:53:29.328814+00:00
-- url     : https://prove2.me/submissions/2cfb80a2-be9e-4ea3-8873-fd1518c9f883

import Mathlib
import Definitions.hex_7d.hex_18.Def_ColourApproxDecode_RhombusTree
import Theorems.hex_5b.hex_62.Thm_ColourApproxDecode_lemma_10
import Theorems.hex_ee.hex_cf.Thm_ColourApproxDecode_lemma_11

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open ColourApproxDecode

namespace CAD4

lemma mem_syndrome_iff (X : Finset Tri) (p : Node) :
    p ∈ syndrome X ↔ (X.filter (fun t => p ∈ verts t)).card % 2 = 1 := by
  unfold syndrome incidence
  rw [Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    have hpos : 0 < (X.filter (fun t => p ∈ verts t)).card := by omega
    obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter] at ht
    exact Finset.mem_biUnion.mpr ⟨t, ht.1, ht.2⟩

lemma card_symmDiff_mod (A B : Finset Tri) : (symmDiff A B).card % 2 = (A.card + B.card) % 2 := by
  classical
  have h1 : symmDiff A B = (A \ B) ∪ (B \ A) := rfl
  have hd : Disjoint (A \ B) (B \ A) := disjoint_sdiff_sdiff
  have h2 := Finset.card_sdiff_add_card_inter A B
  have h3 := Finset.card_sdiff_add_card_inter B A
  rw [h1, Finset.card_union_of_disjoint hd]
  rw [Finset.inter_comm] at h3
  omega

lemma syndrome_symmDiff (X Y : Finset Tri) :
    syndrome (symmDiff X Y) = symmDiff (syndrome X) (syndrome Y) := by
  ext p
  rw [Finset.mem_symmDiff, mem_syndrome_iff, mem_syndrome_iff, mem_syndrome_iff]
  have : (symmDiff X Y).filter (fun t => p ∈ verts t) =
      symmDiff (X.filter (fun t => p ∈ verts t)) (Y.filter (fun t => p ∈ verts t)) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_symmDiff]
    tauto
  rw [this, card_symmDiff_mod]
  omega

lemma mem_of_mem_symmDiff {A B : Finset Tri} {t : Tri} (h : t ∈ symmDiff A B) : t ∈ A ∨ t ∈ B := by
  rw [Finset.mem_symmDiff] at h
  tauto

lemma card_symmDiff_le' (A B : Finset Tri) : (symmDiff A B).card ≤ A.card + B.card := by
  classical
  have h1 : symmDiff A B = (A \ B) ∪ (B \ A) := rfl
  rw [h1]
  refine (Finset.card_union_le _ _).trans ?_
  exact Nat.add_le_add (Finset.card_le_card Finset.sdiff_subset) (Finset.card_le_card Finset.sdiff_subset)

/-- Symmetric difference of a family indexed by a list. -/
def SD (G : Tri → Finset Tri) : List Tri → Finset Tri
  | [] => ∅
  | x :: l => symmDiff (G x) (SD G l)

lemma syndrome_SD (G H : Tri → Finset Tri) (l : List Tri)
    (h : ∀ x ∈ l, syndrome (G x) = syndrome (H x)) : syndrome (SD G l) = syndrome (SD H l) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [SD]
    rw [syndrome_symmDiff, syndrome_symmDiff, h x List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

lemma SD_single (l : List Tri) (hl : l.Nodup) : SD (fun x => {x}) l = l.toFinset := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.nodup_cons] at hl
    simp only [SD, List.toFinset_cons]
    rw [ih hl.2]
    ext t
    simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert, List.mem_toFinset]
    by_cases htx : t = x
    · subst htx; simp [hl.1]
    · simp [htx]

lemma mem_SD (G : Tri → Finset Tri) (l : List Tri) (t : Tri) (h : t ∈ SD G l) :
    ∃ x ∈ l, t ∈ G x := by
  induction l with
  | nil => simp [SD] at h
  | cons x l ih =>
    simp only [SD] at h
    rcases mem_of_mem_symmDiff h with h | h
    · exact ⟨x, List.mem_cons_self, h⟩
    · obtain ⟨y, hy, hty⟩ := ih h
      exact ⟨y, List.mem_cons_of_mem _ hy, hty⟩

lemma card_SD (G : Tri → Finset Tri) (l : List Tri) :
    (SD G l).card ≤ (l.map (fun x => (G x).card)).sum := by
  induction l with
  | nil => simp [SD]
  | cons x l ih =>
    simp only [SD, List.map_cons, List.sum_cons]
    exact (card_symmDiff_le' _ _).trans (Nat.add_le_add_left ih _)

lemma fixCost_nonneg (ℓ : ℕ) (o : ℤ × ℤ) (M : ℕ) (x : Tri) : 0 ≤ fixCost ℓ o M x := by
  unfold fixCost
  split_ifs
  · positivity
  · exact le_refl _

lemma card_offsets (ℓ : ℕ) : ((offsets ℓ).card : ℝ) = ((2 : ℝ) ^ ℓ) ^ 2 := by
  unfold offsets
  rw [Finset.card_product, Int.card_Icc]
  have : (-1 + 1 - -(2 : ℤ) ^ ℓ).toNat = 2 ^ ℓ := by
    rw [show (-1 + 1 - -(2 : ℤ) ^ ℓ) = ((2 ^ ℓ : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
  rw [this]
  push_cast
  ring

lemma InR0_of_box (ℓ : ℕ) (o : ℤ × ℤ) (ho : o ∈ offsets ℓ) (p : Node)
    (hp : p ∈ syndromeBox (2 ^ ℓ)) : InR0 ℓ o p := by
  unfold offsets at ho
  unfold syndromeBox at hp
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at ho
  rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico] at hp
  push_cast at hp
  refine ⟨by linarith [ho.1.2], by linarith [ho.1.1, hp.1.2], by linarith [ho.2.2],
    by linarith [ho.2.1, hp.2.2]⟩

end CAD4

open CAD4 in
theorem solution (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (M : ℕ) (hM : IsPow2 M) (E : Finset Tri) :
    ∃ o ∈ offsets ℓ, ∃ E' : Finset Tri,
      IsPortalRespecting ℓ o M E' ∧ syndrome E' = syndrome E ∧
      (E'.card : ℝ) ≤ (1 + 22 * Real.logb 2 (2 ^ ℓ) / (3 * M)) * E.card ∧
      ((∀ t ∈ E, verts t ⊆ syndromeBox (2 ^ ℓ)) → ∀ t ∈ E', ∀ p ∈ verts t, InR0 ℓ o p) := by
  classical
  set c : ℝ := 22 * Real.logb 2 (2 ^ ℓ) / (3 * M) with hc
  -- averaging over the offsets
  have hL : (0 : ℝ) < ((2 : ℝ) ^ ℓ) ^ 2 := by positivity
  have hsum : ∑ o ∈ offsets ℓ, ∑ x ∈ E, fixCost ℓ o M x ≤ ∑ o ∈ offsets ℓ, c * E.card := by
    rw [Finset.sum_comm]
    calc ∑ x ∈ E, ∑ o ∈ offsets ℓ, fixCost ℓ o M x ≤ ∑ x ∈ E, c * ((2 : ℝ) ^ ℓ) ^ 2 := by
          apply Finset.sum_le_sum
          intro x _
          have := ColourApproxDecode.lemma_11 ℓ hℓ M hM x
          rw [div_le_iff₀ hL] at this
          exact this
      _ = ∑ o ∈ offsets ℓ, c * E.card := by
          rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, card_offsets]
          ring
  have hne : (offsets ℓ).Nonempty := by
    refine ⟨(-1, -1), ?_⟩
    unfold offsets
    rw [Finset.mem_product, Finset.mem_Icc]
    simp only [Finset.mem_Icc, le_refl, and_true]
    constructor <;> · have : (1 : ℤ) ≤ 2 ^ ℓ := one_le_pow₀ (by norm_num)
                      linarith
  obtain ⟨o, ho, hoc⟩ := Finset.exists_le_of_sum_le hne hsum
  refine ⟨o, ho, ?_⟩
  -- the forbidden errors and their replacements
  set Forb := E.filter (fun x => ∃ j : ℕ, j + 2 ≤ ℓ ∧ IsForbidden ℓ o M j x) with hForb
  have hfix : ∀ x ∈ Forb, ∃ Ef : Finset Tri, IsPortalRespecting ℓ o M Ef ∧
      syndrome Ef = syndrome {x} ∧ (Ef.card : ℝ) ≤ fixCost ℓ o M x ∧
      ((∀ p ∈ verts x, InR0 ℓ o p) → ∀ t ∈ Ef, ∀ p ∈ verts t, InR0 ℓ o p) := by
    intro x hx
    have hxF := (Finset.mem_filter.mp hx).2
    obtain ⟨Ef, h1, h2, h3, h4⟩ := ColourApproxDecode.lemma_10 ℓ hℓ o M hM x hxF
      (Nat.find (p := fun i => IsBoundaryErr ℓ o i x) ⟨hxF.choose, hxF.choose_spec.2.1⟩)
      (Nat.find_spec (p := fun i => IsBoundaryErr ℓ o i x) ⟨hxF.choose, hxF.choose_spec.2.1⟩)
      (fun j hj => Nat.find_min (p := fun i => IsBoundaryErr ℓ o i x)
        ⟨hxF.choose, hxF.choose_spec.2.1⟩ hj)
    refine ⟨Ef, h1, h2, ?_, fun hR t ht p hp => (h4 hR t ht p hp).1⟩
    unfold fixCost
    rw [dif_pos hxF]
    exact h3
  choose! F hF using hfix
  refine ⟨symmDiff (E \ Forb) (SD F Forb.toList), ?_, ?_, ?_, ?_⟩
  · -- portal respecting
    intro t ht j hj
    rcases mem_of_mem_symmDiff ht with h | h
    · rw [Finset.mem_sdiff] at h
      intro hforb
      apply h.2
      exact Finset.mem_filter.mpr ⟨h.1, j, hj, hforb⟩
    · obtain ⟨x, hx, htx⟩ := mem_SD F _ t h
      rw [Finset.mem_toList] at hx
      exact (hF x hx).1 t htx j hj
  · -- syndrome
    rw [syndrome_symmDiff, syndrome_SD F (fun x => {x}) _
      (fun x hx => (hF x (Finset.mem_toList.mp hx)).2.1), SD_single _ (Finset.nodup_toList _),
      Finset.toList_toFinset, ← syndrome_symmDiff]
    congr 1
    ext t
    simp only [Finset.mem_symmDiff, Finset.mem_sdiff]
    have hsub : t ∈ Forb → t ∈ E := fun h => (Finset.mem_filter.mp h).1
    tauto
  · -- weight
    have h1 := card_symmDiff_le' (E \ Forb) (SD F Forb.toList)
    have h2 := card_SD F Forb.toList
    have h3 : (E \ Forb).card ≤ E.card := Finset.card_le_card Finset.sdiff_subset
    have hsumL : ((Forb.toList.map (fun x => (F x).card)).sum : ℝ) = ∑ x ∈ Forb, ((F x).card : ℝ) := by
      rw [Finset.sum_map_toList]
      push_cast
      rfl
    have h4 : ∑ x ∈ Forb, ((F x).card : ℝ) ≤ ∑ x ∈ Forb, fixCost ℓ o M x :=
      Finset.sum_le_sum (fun x hx => (hF x hx).2.2.1)
    have h5 : ∑ x ∈ Forb, fixCost ℓ o M x ≤ ∑ x ∈ E, fixCost ℓ o M x :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun x _ _ => fixCost_nonneg ℓ o M x)
    have h12 : ((symmDiff (E \ Forb) (SD F Forb.toList)).card : ℝ) ≤
        (E.card : ℝ) + ((Forb.toList.map (fun x => (F x).card)).sum : ℝ) := by
      have : (symmDiff (E \ Forb) (SD F Forb.toList)).card ≤
          E.card + (Forb.toList.map (fun x => (F x).card)).sum := by omega
      exact_mod_cast this
    rw [hsumL] at h12
    calc ((symmDiff (E \ Forb) (SD F Forb.toList)).card : ℝ)
        ≤ (E.card : ℝ) + ∑ x ∈ E, fixCost ℓ o M x := by linarith
      _ ≤ (E.card : ℝ) + c * E.card := by linarith
      _ = (1 + c) * E.card := by ring
  · -- locality
    intro hbox t ht p hp
    rcases mem_of_mem_symmDiff ht with h | h
    · rw [Finset.mem_sdiff] at h
      exact InR0_of_box ℓ o ho p (hbox t h.1 hp)
    · obtain ⟨x, hx, htx⟩ := mem_SD F _ t h
      rw [Finset.mem_toList] at hx
      have hxE : x ∈ E := (Finset.mem_filter.mp hx).1
      exact (hF x hx).2.2.2 (fun q hq => InR0_of_box ℓ o ho q (hbox x hxE hq)) t htx p hp
