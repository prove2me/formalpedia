-- Prove2me | solution 1 for PriorAgnosticAgg.RegGen_six_point_test
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T13:26:27.415585+00:00
-- url     : https://prove2.me/submissions/b793044c-125b-4a78-b2f9-2891a0ad2930

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_70.hex_b1.Thm_PriorAgnosticAgg_RegGen_finite_structure_ge

universe u

namespace PriorAgnosticAgg

namespace SixPt

noncomputable def M0 : ℕ → ℕ → ℝ
  | 0, 0 => 3/20 | 1, 1 => 3/20 | 2, 4 => 1/20 | 3, 5 => 1/20 | 4, 2 => 1/20 | 5, 3 => 1/20
  | _, _ => 0

noncomputable def M1 : ℕ → ℕ → ℝ
  | 0, 3 => 1/20 | 1, 2 => 1/20 | 2, 1 => 1/20 | 3, 0 => 1/20 | 4, 5 => 3/20 | 5, 4 => 3/20
  | _, _ => 0

noncomputable def W : Bool → Fin 6 → Fin 6 → ℝ := fun b i j =>
  if b then M1 i.val j.val else M0 i.val j.val

lemma W_nonneg : ∀ b i j, 0 ≤ W b i j := by
  intro b i j
  fin_cases i <;> fin_cases j <;> cases b <;> norm_num [W, M0, M1]

lemma W_sum : ∑ b, ∑ i, ∑ j, W b i j = 1 := by
  simp [Fintype.sum_bool, Fin.sum_univ_six, W, M0, M1]
  norm_num

set_option maxRecDepth 10000 in
lemma value (f : ℝ → ℝ → ℝ) :
    (∑ i, ∑ j, (W false i j + W true i j) *
        (f ((∑ j', W true i j') / ∑ j', (W false i j' + W true i j'))
           ((∑ i', W true i' j) / ∑ i', (W false i' j + W true i' j))
          - W true i j / (W false i j + W true i j)) ^ 2)
      = 3 / 10 * f (1 / 4) (1 / 4) ^ 2 + 1 / 10 * (f (1 / 4) (1 / 2) - 1) ^ 2
        + 1 / 10 * (f (1 / 2) (1 / 4) - 1) ^ 2 + 1 / 10 * f (1 / 2) (3 / 4) ^ 2
        + 1 / 10 * f (3 / 4) (1 / 2) ^ 2 + 3 / 10 * (f (3 / 4) (3 / 4) - 1) ^ 2 := by
  simp [W, Fin.sum_univ_six, M0, M1]
  norm_num
  ring_nf

end SixPt

theorem RegGen_six_point_test_aux (f : ℝ → ℝ → ℝ) :
    ((3 / 10 * f (1 / 4) (1 / 4) ^ 2 + 1 / 10 * (f (1 / 4) (1 / 2) - 1) ^ 2
        + 1 / 10 * (f (1 / 2) (1 / 4) - 1) ^ 2 + 1 / 10 * f (1 / 2) (3 / 4) ^ 2
        + 1 / 10 * f (3 / 4) (1 / 2) ^ 2 + 3 / 10 * (f (3 / 4) (3 / 4) - 1) ^ 2 : ℝ) : EReal)
      ≤ Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) ∧
    ((3 / 10 * f (1 / 4) (1 / 4) ^ 2 + 1 / 10 * (f (1 / 4) (1 / 2) - 1) ^ 2
        + 1 / 10 * (f (1 / 2) (1 / 4) - 1) ^ 2 + 1 / 10 * f (1 / 2) (3 / 4) ^ 2
        + 1 / 10 * f (3 / 4) (1 / 2) ^ 2 + 3 / 10 * (f (3 / 4) (3 / 4) - 1) ^ 2 : ℝ) : EReal)
      ≤ RegGen.{u} f := by
  have H := RegGen_finite_structure_ge.{u} f 6 6 SixPt.W SixPt.W_nonneg SixPt.W_sum
  rw [SixPt.value f] at H
  exact H

theorem RegGen_diag_band_insufficient_aux :
    ∃ f : ℝ → ℝ → ℝ, Continuous (fun p : ℝ × ℝ => f p.1 p.2) ∧
      (∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1, f x y ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ x : ℝ, min (1 / 2) (2 * x - 1 / 2) ≤ f x x ∧ f x x ≤ max (1 / 2) (2 * x - 1 / 2)) ∧
      ((21 / 80 : ℝ) : EReal) ≤ Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) ∧
      ((21 / 80 : ℝ) : EReal) ≤ RegGen.{u} f := by
  set s : ℝ → ℝ := fun Y => max 0 (min Y (1 / 4 - Y)) + min 0 (max Y (-1 / 4 - Y)) with hs
  refine ⟨fun x y => (x + y) / 2 + s ((x + y) / 2 - 1 / 2), ?_, ?_, ?_, ?_⟩
  · simp only [hs]; fun_prop
  · intro x hx y hy
    obtain ⟨hx0, hx1⟩ := hx; obtain ⟨hy0, hy1⟩ := hy
    simp only [hs, Set.mem_Icc]
    constructor <;>
    · simp only [max_def, min_def]; split_ifs <;> linarith
  · intro x
    simp only [hs]
    constructor <;>
    · simp only [max_def, min_def]; split_ifs <;> linarith
  · have H := RegGen_six_point_test_aux.{u} (fun x y => (x + y) / 2 + s ((x + y) / 2 - 1 / 2))
    have hv : (3 / 10 * ((1/4 + 1/4) / 2 + s ((1/4 + 1/4) / 2 - 1 / 2)) ^ 2
        + 1 / 10 * ((1/4 + 1/2) / 2 + s ((1/4 + 1/2) / 2 - 1 / 2) - 1) ^ 2
        + 1 / 10 * ((1/2 + 1/4) / 2 + s ((1/2 + 1/4) / 2 - 1 / 2) - 1) ^ 2
        + 1 / 10 * ((1/2 + 3/4) / 2 + s ((1/2 + 3/4) / 2 - 1 / 2)) ^ 2
        + 1 / 10 * ((3/4 + 1/2) / 2 + s ((3/4 + 1/2) / 2 - 1 / 2)) ^ 2
        + 3 / 10 * ((3/4 + 3/4) / 2 + s ((3/4 + 3/4) / 2 - 1 / 2) - 1) ^ 2 : ℝ) = 21 / 80 := by
      simp only [hs]; norm_num [max_def, min_def]
    rw [hv] at H
    exact H

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (f : ℝ → ℝ → ℝ) :
    ((3 / 10 * f (1 / 4) (1 / 4) ^ 2 + 1 / 10 * (f (1 / 4) (1 / 2) - 1) ^ 2
        + 1 / 10 * (f (1 / 2) (1 / 4) - 1) ^ 2 + 1 / 10 * f (1 / 2) (3 / 4) ^ 2
        + 1 / 10 * f (3 / 4) (1 / 2) ^ 2 + 3 / 10 * (f (3 / 4) (3 / 4) - 1) ^ 2 : ℝ) : EReal)
      ≤ Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) ∧
    ((3 / 10 * f (1 / 4) (1 / 4) ^ 2 + 1 / 10 * (f (1 / 4) (1 / 2) - 1) ^ 2
        + 1 / 10 * (f (1 / 2) (1 / 4) - 1) ^ 2 + 1 / 10 * f (1 / 2) (3 / 4) ^ 2
        + 1 / 10 * f (3 / 4) (1 / 2) ^ 2 + 3 / 10 * (f (3 / 4) (3 / 4) - 1) ^ 2 : ℝ) : EReal)
      ≤ RegGen.{u} f :=
  RegGen_six_point_test_aux.{u} f
