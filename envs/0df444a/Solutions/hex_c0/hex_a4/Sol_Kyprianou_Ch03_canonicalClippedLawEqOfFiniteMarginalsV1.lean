-- Prove2me | solution 1 for Kyprianou.Ch03.canonicalClippedLawEqOfFiniteMarginalsV1
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-12-01T01:34:11.018195+00:00
-- url     : https://prove2.me/submissions/d86882d3-2262-44f5-ab10-e4cc263ffca0

import Mathlib
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω]
    (X : NNReal → Ω → ℝ) (hX : ∀ u, Measurable (X u))
    (D : Measure Ω) (hD : D Set.univ = 1)
    (M : Measure (NNReal → ℝ)) (hM : M Set.univ = 1)
    (t : NNReal)
    (hMarg : ∀ J : Finset NNReal, (∀ j ∈ J, j ≤ t) →
      M.map (fun path (j : J) => path j.val) =
        D.map (fun w (j : J) => X j.val w)) :
    M.map (fun path u => if u ≤ t then path u else 0) =
      D.map (fun w u => if u ≤ t then X u w else 0) := by
  classical
  haveI : IsFiniteMeasure D := ⟨by rw [hD]; exact ENNReal.one_lt_top⟩
  haveI : IsFiniteMeasure M := ⟨by rw [hM]; exact ENNReal.one_lt_top⟩
  have hΦ : Measurable (fun (path : NNReal → ℝ) (u : NNReal) => if u ≤ t then path u else 0) := by
    refine measurable_pi_lambda _ (fun u => ?_)
    by_cases hu : u ≤ t
    · simp only [hu, if_true]; exact measurable_pi_apply u
    · simp only [hu, if_false]; exact measurable_const
  have hΨ : Measurable (fun w (u : NNReal) => if u ≤ t then X u w else 0) := by
    refine measurable_pi_lambda _ (fun u => ?_)
    by_cases hu : u ≤ t
    · simp only [hu, if_true]; exact hX u
    · simp only [hu, if_false]; exact measurable_const
  set ν := D.map (fun w (u : NNReal) => if u ≤ t then X u w else 0)
  have hlim : IsProjectiveLimit ν (fun J => ν.map J.restrict) := fun J => rfl
  refine IsProjectiveLimit.unique ?_ hlim
  intro J
  set J' : Finset NNReal := J.filter (· ≤ t) with hJ'
  let g : (J' → ℝ) → (J → ℝ) := fun x j =>
    if h : (j : NNReal) ≤ t then x ⟨j, Finset.mem_filter.mpr ⟨j.2, h⟩⟩ else 0
  have hg : Measurable g := by
    refine measurable_pi_lambda _ (fun j => ?_)
    by_cases h : (j : NNReal) ≤ t
    · simp only [g, h, dif_pos]; exact measurable_pi_apply _
    · simp only [g, h, dif_neg, not_false_eq_true]; exact measurable_const
  have hr' : Measurable (fun (path : NNReal → ℝ) (j : J') => path j.val) :=
    measurable_pi_lambda _ (fun j => measurable_pi_apply _)
  have hx' : Measurable (fun w (j : J') => X j.val w) :=
    measurable_pi_lambda _ (fun j => hX _)
  have e1 : (J.restrict ∘ fun (path : NNReal → ℝ) (u : NNReal) => if u ≤ t then path u else 0) =
      g ∘ (fun (path : NNReal → ℝ) (j : J') => path j.val) := by
    funext path j
    simp only [Function.comp, Finset.restrict, g]
    by_cases h : (j : NNReal) ≤ t <;> simp [h]
  have e2 : (J.restrict ∘ fun w (u : NNReal) => if u ≤ t then X u w else 0) =
      g ∘ (fun w (j : J') => X j.val w) := by
    funext w j
    simp only [Function.comp, Finset.restrict, g]
    by_cases h : (j : NNReal) ≤ t <;> simp [h]
  simp only [ν]
  rw [Measure.map_map (Finset.measurable_restrict J) hΦ, e1, ← Measure.map_map hg hr',
    hMarg J' (fun j hj => (Finset.mem_filter.mp hj).2), Measure.map_map hg hx', ← e2,
    ← Measure.map_map (Finset.measurable_restrict J) hΨ]
