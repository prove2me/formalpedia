-- Prove2me | solution 1 for KleeWalkup67.FiveStep.extremePoints_faceOf_subset
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T18:52:05.571146+00:00
-- url     : https://prove2.me/submissions/d6960780-88c9-4e04-8502-91e9ddb9d658

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_21.hex_02.Def_Hirsch_walk
import Definitions.hex_98.hex_fb.Def_KleeWalkup67_FiveStep_Polyhedra

open scoped RealInnerProductSpace

namespace KleeWalkup67.FiveStep

lemma lineMap_eq_aux {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    AffineMap.lineMap a b t = (1 - t) • a + t • b := by
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
  module

/-- **Extreme points of a face are extreme points of the polyhedron.** -/
theorem extremePoints_faceOf_subset_aux {d n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d))
    (b : Fin n → ℝ) (I : Finset (Fin n)) :
    Set.extremePoints ℝ (faceOf a b I) ⊆ Set.extremePoints ℝ (Hirsch.Hpoly a b) := by
  intro x hx
  rw [mem_extremePoints_iff_forall_segment] at hx
  rw [mem_extremePoints_iff_forall_segment]
  obtain ⟨hxK, hxext⟩ := hx
  refine ⟨hxK.1, ?_⟩
  intro p hp q hq hseg
  rw [segment_eq_image_lineMap] at hseg
  obtain ⟨t, ht, rfl⟩ := hseg
  rcases eq_or_lt_of_le ht.1 with ht0 | htpos
  · left
    rw [← ht0, AffineMap.lineMap_apply_zero]
  · rcases eq_or_lt_of_le ht.2 with ht1 | htlt
    · right
      rw [ht1, AffineMap.lineMap_apply_one]
    · have hlin : ∀ j, ⟪a j, AffineMap.lineMap p q t⟫
          = (1 - t) * ⟪a j, p⟫ + t * ⟪a j, q⟫ := by
        intro j
        rw [lineMap_eq_aux, inner_add_right, inner_smul_right, inner_smul_right]
      have hpK : p ∈ faceOf a b I := by
        refine ⟨hp, ?_⟩
        intro j hj
        have hrow : ⟪a j, AffineMap.lineMap p q t⟫ = b j := hxK.2 j hj
        have hpj : ⟪a j, p⟫ ≤ b j := hp j
        have hqj : ⟪a j, q⟫ ≤ b j := hq j
        rw [hlin j] at hrow
        have hcomb : (1 - t) * (b j - ⟪a j, p⟫) + t * (b j - ⟪a j, q⟫) = 0 := by
          nlinarith
        have h1 : (1 - t) * (b j - ⟪a j, p⟫) = 0 := by
          nlinarith [mul_nonneg htpos.le (by linarith : 0 ≤ b j - ⟪a j, q⟫)]
        have h2 : b j - ⟪a j, p⟫ = 0 := by
          rcases mul_eq_zero.mp h1 with h | h
          · linarith
          · exact h
        linarith
      have hqK : q ∈ faceOf a b I := by
        refine ⟨hq, ?_⟩
        intro j hj
        have hrow : ⟪a j, AffineMap.lineMap p q t⟫ = b j := hxK.2 j hj
        have hpj : ⟪a j, p⟫ ≤ b j := hp j
        have hqj : ⟪a j, q⟫ ≤ b j := hq j
        rw [hlin j] at hrow
        have hcomb : (1 - t) * (b j - ⟪a j, p⟫) + t * (b j - ⟪a j, q⟫) = 0 := by
          nlinarith
        have h2 : t * (b j - ⟪a j, q⟫) = 0 := by
          nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - t) (by linarith : 0 ≤ b j - ⟪a j, p⟫)]
        have h3 : b j - ⟪a j, q⟫ = 0 := by
          rcases mul_eq_zero.mp h2 with h | h
          · linarith
          · exact h
        linarith
      rcases hxext p hpK q hqK (by
        rw [segment_eq_image_lineMap]
        exact ⟨t, ht, rfl⟩) with h | h
      · exact Or.inl h
      · exact Or.inr h

end KleeWalkup67.FiveStep

open KleeWalkup67.FiveStep in
/-- **Extreme points of a face are extreme points of the polyhedron.**  For any finite
system of linear inequalities in `ℝ^d` and any set `I` of rows, a point of the face
`faceOf a b I` that is extreme in that face is an extreme point of the polyhedron
`Hpoly a b`. -/
theorem solution {d n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (I : Finset (Fin n)) :
    Set.extremePoints ℝ (KleeWalkup67.FiveStep.faceOf a b I)
      ⊆ Set.extremePoints ℝ (Hirsch.Hpoly a b) :=
  extremePoints_faceOf_subset_aux a b I