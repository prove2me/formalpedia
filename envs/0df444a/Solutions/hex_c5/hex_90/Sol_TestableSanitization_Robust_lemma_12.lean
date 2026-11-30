-- Prove2me | solution 1 for TestableSanitization.Robust.lemma_12
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-28T15:03:07.517667+00:00
-- url     : https://prove2.me/submissions/92ab514a-753b-45c6-a612-f4dd0b1caf34

import Mathlib
import Definitions.hex_07.hex_a8.Def_TestableSanitization_Robust_Boundary

set_option autoImplicit false
open MeasureTheory TestableSanitization.Robust

theorem solution (d : ℕ) (hd : 1 ≤ d) (D : Measure (Pt d)) [IsProbabilityMeasure D]
    (f : Pt d → ℝ) (hf : IsClassifier f) (δ b : ℝ) (hδ : 0 < δ) (hb : 0 < b) (hb' : b < 1) :
    NS D δ f ≤ boundaryMass D δ f ∧
      Iso D δ f b ≤ D {x | 0 < lns f δ x} ∧
      D {x | 0 < lns f δ x} ≤ boundaryMass D δ f := by
  haveI : Nontrivial (Pt d) := by
    apply Module.nontrivial_of_finrank_pos (R := ℝ)
    rw [finrank_euclideanSpace_fin]; omega
  -- off the boundary, lnsE vanishes
  have key : ∀ x, x ∉ boundarySet δ f → lnsE f δ x = 0 := by
    intro x hx
    unfold lnsE U RegretBandits.Nonlinear.uniformBall
    apply measure_mono_null (t := {z : Pt d | 1 ≤ ‖z‖})
    · intro z hz
      simp only [Set.mem_setOf_eq] at hz ⊢
      by_contra h
      push_neg at h
      apply hx
      refine ⟨δ • z, ?_, fun h' => hz h'.symm⟩
      rw [norm_smul, Real.norm_of_nonneg hδ.le]
      nlinarith [norm_nonneg z]
    · rw [Measure.smul_apply, smul_eq_mul]
      apply mul_eq_zero_of_right
      rw [Measure.restrict_apply' measurableSet_closedBall]
      apply measure_mono_null (t := Metric.sphere (0 : Pt d) 1)
      · intro z ⟨h1, h2⟩
        simp only [Set.mem_setOf_eq, Metric.mem_closedBall, dist_zero_right] at h1 h2
        simp only [mem_sphere_iff_norm, sub_zero]; linarith
      · exact Measure.addHaar_sphere volume 0 1
  have le1 : ∀ x, lnsE f δ x ≤ 1 := fun x => prob_le_one
  have sub : {x | 0 < lns f δ x} ⊆ boundarySet δ f := by
    intro x hx
    by_contra h
    simp only [Set.mem_setOf_eq, lns, key x h, ENNReal.toReal_zero] at hx
    exact lt_irrefl _ hx
  refine ⟨?_, ?_, measure_mono sub⟩
  · unfold NS boundaryMass
    set T := toMeasurable D (boundarySet δ f)
    calc ∫⁻ x, lnsE f δ x ∂D ≤ ∫⁻ x, T.indicator 1 x ∂D := by
          apply lintegral_mono
          intro x
          by_cases hx : x ∈ T
          · rw [Set.indicator_of_mem hx]; exact le1 x
          · have : x ∉ boundarySet δ f := fun h => hx (subset_toMeasurable D _ h)
            rw [key x this]; exact zero_le
      _ = D T := lintegral_indicator_one (measurableSet_toMeasurable D _)
      _ = D (boundarySet δ f) := measure_toMeasurable _
  · unfold Iso
    apply measure_mono
    intro x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    linarith
