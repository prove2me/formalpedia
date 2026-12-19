-- Prove2me | solution 1 for McFadden1974.MLE.concaveOn_L_and_critical_point_max
-- status  : ACCEPTED   (prove)
-- author  : @Bo Chen
-- created : 2026-12-19T14:39:41.894586+00:00
-- url     : https://prove2.me/submissions/22aff210-0efb-404f-8aad-83393b00128d

import Mathlib
import Definitions.hex_bd.hex_67.Def_McFadden1974_MLE_Model
import Theorems.hex_6a.hex_19.Thm_McFadden1974_MLE_hasGradientAt_L
import Theorems.hex_b3.hex_ac.Thm_McFadden1974_MLE_hasFDerivAt_grad

open McFadden1974.MLE
open scoped RealInnerProductSpace
set_option maxHeartbeats 2200000
noncomputable section

private theorem weightNonneg {K : ℕ} (d : Data K) (n : Fin d.N) (i : Fin (d.J n))
    (x : EuclideanSpace ℝ (Fin K)) : 0 ≤ d.P n i x := by
  unfold Data.P
  positivity

private theorem curvature {K : ℕ} (d : Data K) (x v : EuclideanSpace ℝ (Fin K)) :
    ⟪v, d.hess x v⟫ = - ∑ n, (d.R n : ℝ) *
      ∑ i, d.P n i x * ⟪d.z n i - d.zbar n x, v⟫ ^ 2 := by
  simp only [Data.hess, ContinuousLinearMap.neg_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, inner_neg_right, inner_sum, real_inner_smul_right]
  simp only [sq, real_inner_comm v]

private theorem negativeQ {K : ℕ} (d : Data K) (x v : EuclideanSpace ℝ (Fin K)) :
    ⟪v, d.hess x v⟫ ≤ 0 := by
  rw [curvature]
  exact neg_nonpos.mpr (Finset.sum_nonneg (fun n _ => mul_nonneg (by positivity)
    (Finset.sum_nonneg (fun i _ => mul_nonneg (weightNonneg d n i x) (sq_nonneg _)))))

private def straight {K : ℕ} (x v : EuclideanSpace ℝ (Fin K)) (t : ℝ) := x + t • v

private theorem dstraight {K : ℕ} (x v : EuclideanSpace ℝ (Fin K)) (t : ℝ) :
    HasDerivAt (straight x v) v t := by
  have h := ((hasDerivAt_id' t).smul_const v).const_add x
  rw [one_smul] at h
  exact h

private theorem firstLine {K : ℕ} (d : Data K) (x v : EuclideanSpace ℝ (Fin K)) (t : ℝ) :
    HasDerivAt (d.L ∘ straight x v) ⟪v, d.grad (straight x v t)⟫ t := by
  rw [real_inner_comm]
  exact (hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_L d _)).comp_hasDerivAt t
    (dstraight x v t)

private theorem secondLine {K : ℕ} (d : Data K) (x v : EuclideanSpace ℝ (Fin K)) (t : ℝ) :
    HasDerivAt (deriv (d.L ∘ straight x v)) ⟪v, d.hess (straight x v t) v⟫ t := by
  rw [show deriv (d.L ∘ straight x v) = fun u => ⟪v, d.grad (straight x v u)⟫
    from funext (fun u => (firstLine d x v u).deriv)]
  exact (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt t
    ((hasFDerivAt_grad d _).comp_hasDerivAt t (dstraight x v t))

private theorem fromLine {K : ℕ} (x y : EuclideanSpace ℝ (Fin K)) (a b : ℝ)
    (hab : a + b = 1) :
    straight x (y - x) (a • (0 : ℝ) + b • (1 : ℝ)) = a • x + b • y := by
  simp only [straight, smul_zero, zero_add, smul_eq_mul, mul_one, mul_zero, smul_sub]
  rw [show a = 1 - b by linarith, sub_smul, one_smul]
  abel

private theorem onLine {K : ℕ} (d : Data K) (x v : EuclideanSpace ℝ (Fin K)) :
    ConcaveOn ℝ Set.univ (d.L ∘ straight x v) := by
  have h₁ : Differentiable ℝ (d.L ∘ straight x v) :=
    fun t => (firstLine d x v t).differentiableAt
  have h₂ : Differentiable ℝ (deriv (d.L ∘ straight x v)) :=
    fun t => (secondLine d x v t).differentiableAt
  apply concaveOn_of_deriv2_nonpos (convex_univ) h₁.continuous.continuousOn
    h₁.differentiableOn h₂.differentiableOn
  intro t _
  rw [Function.iterate_succ_apply, Function.iterate_one, (secondLine d x v t).deriv]
  exact negativeQ d _ _

theorem solution {K : ℕ} (d : Data K) :
    ConcaveOn ℝ Set.univ d.L ∧
      ∀ θ : EuclideanSpace ℝ (Fin K), HasGradientAt d.L 0 θ →
        ∀ θ' : EuclideanSpace ℝ (Fin K), d.L θ' ≤ d.L θ := by
  constructor
  · refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    have h := (onLine d x (y - x)).2 (Set.mem_univ 0) (Set.mem_univ 1) ha hb hab
    simp only [Function.comp_apply, fromLine x y a b hab] at h
    simpa [straight] using h
  · intro x hx y
    have hx' : d.grad x = 0 := (hasGradientAt_L d x).unique hx
    have h := (onLine d x (y - x)).slope_le_of_hasDerivAt (Set.mem_univ 0)
      (Set.mem_univ 1) zero_lt_one (firstLine d x (y - x) 0)
    simpa [slope_def_field, straight, hx', sub_nonpos] using h
