-- Prove2me | solution 1 for SignOpNorm.thm1_case_k1
-- status  : ACCEPTED   (prove)
-- author  : @mathandai2026
-- created : 2026-12-07T19:06:36.714328+00:00
-- url     : https://prove2.me/submissions/54c44034-1ce9-41aa-8db6-a8d490ef4c20

import Theorems.hex_a3.hex_03.Thm_SignOpNorm_prop9_k1
import Theorems.hex_27.hex_fe.Thm_SignOpNorm_thm1_k1_test_functions
open SignOpNorm

theorem solution :
    (∀ f : ℝ → ℝ, IsCk 1 f → |J f| ≤ M * normCk 1 f) ∧
    (∀ ε : ℝ, 0 < ε → ∃ f : ℝ → ℝ, IsCk 1 f ∧ (∃ x ∈ I, f x ≠ 0) ∧
      (M - ε) * normCk 1 f ≤ |J f|) ∧
    (∀ f : ℝ → ℝ, IsCk 1 f → (∃ x ∈ I, f x ≠ 0) → |J f| ≠ M * normCk 1 f) := by
  -- A continuous derivative is bounded by its sup on `I`.
  have hsup : ∀ (j : ℕ) (f : ℝ → ℝ), ContinuousOn (iderivI j f) I →
      ∀ x ∈ I, |iderivI j f x| ≤ supNormDeriv j f := fun j f hc x hx =>
    le_csSup (isCompact_Icc.image_of_continuousOn hc.abs).bddAbove ⟨x, hx, rfl⟩
  have hd0 : ∀ f : ℝ → ℝ, iderivI 0 f = f := fun f => iteratedDerivWithin_zero
  have hN : ∀ f : ℝ → ℝ, normCk 1 f = supNormDeriv 0 f + supNormDeriv 1 f := fun f => by
    simp only [normCk, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  -- For `f ∈ C^1(I)`: `|f| ≤ a_0(f)` and `|f'| ≤ a_1(f)` on `I`.
  have hbounds : ∀ f : ℝ → ℝ, IsCk 1 f →
      (∀ x ∈ I, |f x| ≤ supNormDeriv 0 f) ∧ (∀ x ∈ I, |iderivI 1 f x| ≤ supNormDeriv 1 f) := by
    intro f hf
    have hf' : ContDiffOn ℝ ((1 : ℕ) : WithTop ℕ∞) f I := hf
    have hU : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (by norm_num)
    have hc0 : ContinuousOn (iderivI 0 f) I := by rw [hd0]; exact hf'.continuousOn
    have hc1 : ContinuousOn (iderivI 1 f) I :=
      (hf'.continuousOn_derivWithin hU (by norm_num)).congr
        (fun t _ => by simp [iderivI, iteratedDerivWithin_one])
    refine ⟨fun x hx => ?_, hsup 1 f hc1⟩
    have := hsup 0 f hc0 x hx
    rwa [hd0] at this
  -- Prop 9 with `a = a_0(f)`, `b = a_1(f)`.
  have hUE : ∀ f : ℝ → ℝ, IsCk 1 f →
      |J f| ≤ M * normCk 1 f ∧ (|J f| = M * normCk 1 f → ∀ x ∈ I, f x = 0) := by
    intro f hf
    obtain ⟨hB0, hB1⟩ := hbounds f hf
    obtain ⟨hle, heq⟩ := prop9_k1 f hf _ _ hB0 hB1
    rw [hN]
    refine ⟨hle, fun h x hx => ?_⟩
    have h0 := (heq h).1
    have := hB0 x hx
    rw [h0] at this
    exact abs_nonpos_iff.mp this
  refine ⟨fun f hf => (hUE f hf).1, ?_, ?_⟩
  · -- (L): the test functions `f_{ε'}` with `ε' = min(ε/2, 1/4)`.
    intro ε hε
    set ε' := min (ε / 2) (1 / 4) with hε'
    have hε'pos : 0 < ε' := lt_min (by linarith) (by norm_num)
    have hε'le : ε' ≤ 1 / 4 := min_le_right _ _
    have hε'2 : 2 * ε' ≤ ε := by linarith [min_le_left (ε / 2) (1 / 4)]
    obtain ⟨hC, -, -, -, -, hNpos, -, -, -, hJpos, hL⟩ :=
      thm1_k1_test_functions ε' hε'pos hε'le
    refine ⟨fEps ε', hC, ?_, ?_⟩
    · by_contra hcon
      push Not at hcon
      have hJ0 : J (fEps ε') = 0 := by
        unfold J
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun x hx => by
          rw [Set.uIcc_of_le (by norm_num)] at hx
          show Real.sign x * fEps ε' x = 0
          rw [hcon x hx, mul_zero])]
        simp
      linarith
    · have : (M - ε) * normCk 1 (fEps ε') ≤ (M - 2 * ε') * normCk 1 (fEps ε') :=
        mul_le_mul_of_nonneg_right (by linarith) hNpos.le
      linarith
  · -- (E): equality forces `f ≡ 0` on `I`.
    intro f hf ⟨x, hx, hfx⟩ heq
    exact hfx ((hUE f hf).2 heq x hx)
