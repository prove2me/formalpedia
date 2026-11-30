-- Prove2me | solution 1 for SubdetDiameter.Gauss.gaussian_biUnion_normalCone
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:38:40.118628+00:00
-- url     : https://prove2.me/submissions/ea326bdc-3c2e-4a3d-a2b4-30da375f7c15

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_89.hex_1a.Def_SubdetDiameter_Polytope_model
import Theorems.hex_53.hex_79.Thm_SubdetDiameter_Gauss_stdGaussian_hyperplane_null
open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory
theorem solution {n : ℕ} (P : Set (EuclideanSpace ℝ (Fin n)))
    (J : Finset (EuclideanSpace ℝ (Fin n))) (hJ : (J : Set (EuclideanSpace ℝ (Fin n))) ⊆ P) :
    stdGaussian (EuclideanSpace ℝ (Fin n)) (⋃ v ∈ J, FirstOrderOpt.ConvexTheory.normalCone P v) =
      ∑ v ∈ J, stdGaussian (EuclideanSpace ℝ (Fin n))
        (FirstOrderOpt.ConvexTheory.normalCone P v) := by
  have hclosed : ∀ v, IsClosed (FirstOrderOpt.ConvexTheory.normalCone P v) := by
    intro v
    have : FirstOrderOpt.ConvexTheory.normalCone P v =
        ⋂ y ∈ P, {w : EuclideanSpace ℝ (Fin n) | ⟪w, y - v⟫ ≤ 0} := by
      ext w; simp [FirstOrderOpt.ConvexTheory.normalCone]
    rw [this]
    exact isClosed_biInter fun y _ => isClosed_le (by fun_prop) continuous_const
  apply measure_biUnion_finset₀
  · intro v hv w hw hvw
    have hsub : FirstOrderOpt.ConvexTheory.normalCone P v ∩
        FirstOrderOpt.ConvexTheory.normalCone P w ⊆ {x | ⟪x, v - w⟫ = 0} := by
      rintro c ⟨hcv, hcw⟩
      have h1 := hcv w (hJ hw)
      have h2 := hcw v (hJ hv)
      have h3 : ⟪c, w - v⟫ = -⟪c, v - w⟫ := by
        rw [← inner_neg_right, neg_sub]
      simp only [Set.mem_ofPred_eq]
      linarith
    exact measure_mono_null hsub
      (SubdetDiameter.Gauss.stdGaussian_hyperplane_null n (v - w) (sub_ne_zero.mpr hvw))
  · intro v _
    exact (hclosed v).measurableSet.nullMeasurableSet
