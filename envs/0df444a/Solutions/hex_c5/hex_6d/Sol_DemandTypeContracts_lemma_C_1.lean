-- Prove2me | solution 1 for DemandTypeContracts.lemma_C_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:16:21.781577+00:00
-- url     : https://prove2.me/submissions/ba695406-e9aa-49d4-ac06-dd9522d18cf1

import Theorems.hex_d0.hex_88.Thm_DemandTypeContracts_facetNormal_of_demandSet_pair

open scoped BigOperators

namespace DemandTypeContracts

namespace C1

/-- For every set function and every item `i`, the basis vector `e_i` is a facet normal. -/
theorem basisVector_mem_facetNormals {n : ℕ} (f : Valuation n) (i : Fin n) :
    basisVector i ∈ facetNormals f := by
  classical
  set B : ℝ := ∑ S : Bundle n, |f S| with hB
  have hle : ∀ S, |f S| ≤ B := fun S =>
    Finset.single_le_sum (f := fun S => |f S|) (fun _ _ => abs_nonneg _) (Finset.mem_univ S)
  set a : ℝ := f {i} - f ∅ with ha
  set H : ℝ := 4 * B + 1 with hH
  set p : Price n := fun k => if k = i then a else H with hp
  have hcost : ∀ X : Bundle n, bundleCost p X =
      (if i ∈ X then a else 0) + H * (X.filter (fun k => k ≠ i)).card := by
    intro X
    unfold bundleCost
    rw [hp, Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
      Finset.filter_eq']
    split_ifs <;> simp [mul_comm]
  have hu0 : buyerUtility f p ∅ = f ∅ := by
    unfold buyerUtility; rw [hcost]; simp
  have hui : buyerUtility f p {i} = f ∅ := by
    unfold buyerUtility; rw [hcost]
    have : ({i} : Finset (Fin n)).filter (fun k => k ≠ i) = ∅ := by
      ext k; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
        iff_false, not_and]; intro h; exact absurd h
    rw [this]; simp [ha]
  have hother : ∀ X : Bundle n, X ≠ ∅ → X ≠ {i} → buyerUtility f p X < f ∅ := by
    intro X h0 hi
    have hj : ∃ j ∈ X, j ≠ i := by
      by_contra h
      push Not at h
      apply hi
      apply Finset.eq_singleton_iff_unique_mem.mpr
      obtain ⟨j, hjX⟩ := Finset.nonempty_iff_ne_empty.mpr h0
      have := h j hjX
      subst this
      exact ⟨hjX, h⟩
    obtain ⟨j, hjX, hji⟩ := hj
    have hcard : 1 ≤ (X.filter (fun k => k ≠ i)).card :=
      Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hjX, hji⟩⟩
    have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hle ∅)
    have hH0 : 0 ≤ H := by rw [hH]; linarith
    have hHc : H ≤ H * (X.filter (fun k => k ≠ i)).card := by
      have : (1 : ℝ) ≤ (X.filter (fun k => k ≠ i)).card := by exact_mod_cast hcard
      nlinarith
    unfold buyerUtility
    rw [hcost]
    have h1 := abs_le.mp (hle X)
    have h2 := abs_le.mp (hle {i})
    have h3 := abs_le.mp (hle ∅)
    split_ifs <;> linarith
  have hD : demandSet f p = {({i} : Bundle n), ∅} := by
    ext X
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hX
      by_contra h
      push Not at h
      have := hX ∅
      have := hother X (Finset.nonempty_iff_ne_empty.mp h.2) h.1
      linarith
    · rintro (rfl | rfl)
      · intro T
        rw [hui]
        by_cases h0 : T = ∅
        · rw [h0, hu0]
        by_cases h1 : T = {i}
        · rw [h1, hui]
        exact (hother T h0 h1).le
      · intro T
        rw [hu0]
        by_cases h0 : T = ∅
        · rw [h0, hu0]
        by_cases h1 : T = {i}
        · rw [h1, hui]
        exact (hother T h0 h1).le
  have hne : ({i} : Bundle n) ≠ ∅ := Finset.singleton_ne_empty i
  have key := facetNormal_of_demandSet_pair f p {i} ∅ hne hD
  have hv : (fun k => indicator ({i} : Bundle n) k - indicator (∅ : Bundle n) k :
      SignedVector n) = basisVector i := by
    funext k
    simp [indicator, basisVector]
  rw [hv] at key
  exact key

end C1

end DemandTypeContracts

open DemandTypeContracts in
theorem solution :
    ∀ {n : ℕ}, 0 < n → ∀ (V : Cover n), IsDemandCover V →
      (demandType V).Nonempty → ∀ i : Fin n, basisVector i ∈ V := by
  rintro n - V - ⟨f, -, hf⟩ i
  exact hf (C1.basisVector_mem_facetNormals f i)
