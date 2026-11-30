-- Prove2me | solution 1 for SubdetDiameter.Gauss.mem_normalCone_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:46:49.421085+00:00
-- url     : https://prove2.me/submissions/7283b9ce-6ed0-41d9-9885-45a4af38b8c9

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_89.hex_1a.Def_SubdetDiameter_Polytope_model
open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory
namespace SubdetDiameter.Gauss.Aux_mem_normalCone_iff
theorem hpoly_isClosed {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ) :
    IsClosed (Hirsch.Hpoly a b) := by
  have : Hirsch.Hpoly a b = ⋂ i, {x : EuclideanSpace ℝ (Fin n) | ⟪a i, x⟫ ≤ b i} := by
    ext x; simp [Hirsch.Hpoly]
  rw [this]
  exact isClosed_iInter fun i => isClosed_le (continuous_const.inner continuous_id)
    continuous_const
theorem hpoly_convex {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ) :
    Convex ℝ (Hirsch.Hpoly a b) := by
  intro x hx y hy s t hs ht hst i
  have h1 := hx i
  have h2 := hy i
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have e : b i = s * b i + t * b i := by rw [← add_mul, hst, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left h1 hs, mul_le_mul_of_nonneg_left h2 ht]
end SubdetDiameter.Gauss.Aux_mem_normalCone_iff
theorem solution {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℝ)
    (hbdd : Bornology.IsBounded (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b))
    (v : EuclideanSpace ℝ (Fin n)) (hv : v ∈ Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b)
    (c : EuclideanSpace ℝ (Fin n)) :
    c ∈ FirstOrderOpt.ConvexTheory.normalCone
        (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b) v ↔
      ∀ w ∈ Set.extremePoints ℝ (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b),
        ⟪c, w⟫ ≤ ⟪c, v⟫ := by
  set P := Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b with hP
  constructor
  · intro hc w hw
    have := hc w (extremePoints_subset hw)
    rw [inner_sub_right] at this
    linarith
  · intro hc y hy
    have hcpt : IsCompact P := Metric.isCompact_of_isClosed_isBounded
      (SubdetDiameter.Gauss.Aux_mem_normalCone_iff.hpoly_isClosed _ _) hbdd
    have hconv : Convex ℝ P := SubdetDiameter.Gauss.Aux_mem_normalCone_iff.hpoly_convex _ _
    set H : Set (EuclideanSpace ℝ (Fin n)) := {y | ⟪c, y⟫ ≤ ⟪c, v⟫} with hH
    have hHc : IsClosed H := isClosed_le (continuous_const.inner continuous_id) continuous_const
    have hHv : Convex ℝ H := by
      intro x hx z hz s t hs ht hst
      simp only [hH, Set.mem_ofPred_eq] at hx hz ⊢
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      have e : ⟪c, v⟫ = s * ⟪c, v⟫ + t * ⟪c, v⟫ := by rw [← add_mul, hst, one_mul]
      nlinarith [mul_le_mul_of_nonneg_left hx hs, mul_le_mul_of_nonneg_left hz ht]
    have hsub : closure (convexHull ℝ (Set.extremePoints ℝ P)) ⊆ H :=
      closure_minimal (convexHull_min (fun w hw => hc w hw) hHv) hHc
    rw [closure_convexHull_extremePoints hcpt hconv] at hsub
    have := hsub hy
    simp only [hH, Set.mem_ofPred_eq] at this
    rw [inner_sub_right]
    linarith
