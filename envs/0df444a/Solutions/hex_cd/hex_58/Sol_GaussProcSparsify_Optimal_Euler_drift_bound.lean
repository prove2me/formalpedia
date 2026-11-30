-- Prove2me | solution 1 for GaussProcSparsify.Optimal.Euler.drift_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:50:55.681029+00:00
-- url     : https://prove2.me/submissions/40270f64-758e-448e-86e6-ee2bf42f2e4b

import Mathlib
import Definitions.hex_b5.hex_ec.Def_GaussProcSparsify_Optimal_Euler
import Theorems.hex_65.hex_e2.Thm_GaussProcSparsify_Optimal_Euler_weight_mean_bound

open MeasureTheory
open GaussProcSparsify.Optimal GaussProcSparsify.Optimal.Euler
open scoped RealInnerProductSpace

namespace F3D

lemma sum_pos' {n : ℕ} {ι : Type} [Fintype ι] [Nonempty ι] (β : ℝ) (p : ι → Vec n) (α : ι → ℝ)
    (g : Vec n) : 0 < ∑ r, Real.exp (β * (inner ℝ g (p r) + α r)) :=
  Finset.sum_pos (fun r _ => Real.exp_pos _) Finset.univ_nonempty

lemma weight_pos {n : ℕ} {ι : Type} [Fintype ι] [Nonempty ι] (β : ℝ) (p : ι → Vec n)
    (α : ι → ℝ) (i : ι) (g : Vec n) : 0 < affWeight β p α i g :=
  div_pos (Real.exp_pos _) (sum_pos' β p α g)

lemma weight_le_one {n : ℕ} {ι : Type} [Fintype ι] [Nonempty ι] (β : ℝ) (p : ι → Vec n)
    (α : ι → ℝ) (i : ι) (g : Vec n) : affWeight β p α i g ≤ 1 := by
  unfold affWeight
  rw [div_le_one (sum_pos' β p α g)]
  exact Finset.single_le_sum (f := fun r => Real.exp (β * (inner ℝ g (p r) + α r)))
    (fun r _ => (Real.exp_pos _).le) (Finset.mem_univ i)

lemma weight_shift {n : ℕ} {ι : Type} [Fintype ι] [Nonempty ι] (β : ℝ) (hβ : 0 < β)
    (p : ι → Vec n) (α : ι → ℝ) (D : ℝ) (hD : ∀ i r, ‖p i - p r‖ ≤ D) (i : ι) (x y : Vec n) :
    affWeight β p α i (x + y) ≤ affWeight β p α i x * Real.exp (β * D * ‖y‖) := by
  unfold affWeight
  set S := ∑ r, Real.exp (β * (inner ℝ x (p r) + α r))
  have hS : 0 < S := sum_pos' β p α x
  have hSy := sum_pos' β p α (x + y)
  have hsplit : ∀ r, Real.exp (β * (inner ℝ (x + y) (p r) + α r)) =
      Real.exp (β * (inner ℝ x (p r) + α r)) * Real.exp (β * inner ℝ y (p r)) := by
    intro r; rw [← Real.exp_add, inner_add_left]; ring_nf
  set a := β * inner ℝ y (p i)
  have hlow : Real.exp (a - β * D * ‖y‖) * S ≤ ∑ r, Real.exp (β * (inner ℝ (x + y) (p r) + α r)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [hsplit r, mul_comm (Real.exp (a - _))]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
    have h1 : inner ℝ y (p i) - inner ℝ y (p r) ≤ ‖y‖ * D := by
      rw [← inner_sub_right]
      exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hD i r) (norm_nonneg _))
    have : β * (inner ℝ y (p i) - inner ℝ y (p r)) ≤ β * (‖y‖ * D) :=
      mul_le_mul_of_nonneg_left h1 hβ.le
    simp only [a]; nlinarith
  rw [div_le_iff₀ hSy, hsplit i]
  calc Real.exp (β * (inner ℝ x (p i) + α i)) * Real.exp a
      = Real.exp (β * (inner ℝ x (p i) + α i)) / S * Real.exp (β * D * ‖y‖) *
          (Real.exp (a - β * D * ‖y‖) * S) := by
        rw [Real.exp_sub]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow (by positivity)

end F3D

theorem solution {n : ℕ} {ι : Type} [Fintype ι] [Nonempty ι]
    (β : ℝ) (hβ : 0 < β) (p : ι → Vec n) (α : ι → ℝ) (u : ι → Vec n) (D : ℝ)
    (hD : ∀ i r, ‖p i - p r‖ ≤ D) (i : ι) :
    |drift β p α u i| ≤ ‖u i‖ ^ 2 / 2 + β * D * ‖u i‖ := by
  unfold drift
  exact weight_mean_bound (affWeight β p α i) (by unfold affWeight; fun_prop)
    (F3D.weight_pos β p α i) (F3D.weight_le_one β p α i) (β * D)
    (F3D.weight_shift β hβ p α D hD i) (u i)
