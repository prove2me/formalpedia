-- Prove2me | solution 1 for P2M_DeGiorgi_abs_det_fderiv_inversion_zero_one__88143dbe77db
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:04:13.033752+00:00
-- url     : https://prove2.me/submissions/155e5bac-3d91-4fa0-83ee-bef1f6aedf5e

import Definitions.hex_92.hex_e0.Def_DeGiorgi_BallExtension_Core
import Definitions.hex_bf.hex_95.Def_DeGiorgi_BallExtension_Geometry

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution {x : E} (hx : x ≠ (0 : E)) :
    |(fderiv ℝ (EuclideanGeometry.inversion (0 : E) 1) x).det| =
      ((1 / dist x (0 : E)) ^ 2) ^ Module.finrank ℝ E := by
  have hfd :
      HasFDerivAt (EuclideanGeometry.inversion (0 : E) 1)
        (((1 / dist x (0 : E)) ^ 2) • ((ℝ ∙ x)ᗮ.reflection : E →L[ℝ] E)) x := by
    simpa using
      (EuclideanGeometry.hasFDerivAt_inversion (c := (0 : E)) (R := (1 : ℝ)) hx)
  have hreflect :
      ((((ℝ ∙ x)ᗮ.reflection : E →L[ℝ] E)).det : ℝ) = -1 := by
    rw [ContinuousLinearMap.det]
    calc
      LinearMap.det ((((ℝ ∙ x)ᗮ.reflection : E →L[ℝ] E)).toLinearMap)
          = (-1 : ℝ) ^ Module.finrank ℝ (((ℝ ∙ x)ᗮ)ᗮ : Submodule ℝ E) := by
              exact ((ℝ ∙ x)ᗮ).det_reflection
      _ = (-1 : ℝ) ^ Module.finrank ℝ (ℝ ∙ x : Submodule ℝ E) := by
            rw [Submodule.orthogonal_orthogonal]
      _ = (-1 : ℝ) ^ (1 : ℕ) := by
            rw [finrank_span_singleton hx]
      _ = -1 := by norm_num
  have hnn : 0 ≤ (((1 / dist x (0 : E)) ^ 2) ^ Module.finrank ℝ E : ℝ) := by
    positivity
  calc
    |(fderiv ℝ (EuclideanGeometry.inversion (0 : E) 1) x).det|
        = |((((1 / dist x (0 : E)) ^ 2) •
            ((ℝ ∙ x)ᗮ.reflection : E →L[ℝ] E)).det)| := by
              rw [hfd.fderiv]
    _ = |(((1 / dist x (0 : E)) ^ 2) ^ Module.finrank ℝ E) *
          ((((ℝ ∙ x)ᗮ.reflection : E →L[ℝ] E)).det)| := by
            simp [ContinuousLinearMap.det, LinearMap.det_smul]
    _ = |(((1 / dist x (0 : E)) ^ 2) ^ Module.finrank ℝ E)| *
          |((((ℝ ∙ x)ᗮ.reflection : E →L[ℝ] E)).det)| := by
            rw [abs_mul]
    _ = (((1 / dist x (0 : E)) ^ 2) ^ Module.finrank ℝ E) * 1 := by
          rw [abs_of_nonneg hnn, hreflect]
          norm_num
    _ = ((1 / dist x (0 : E)) ^ 2) ^ Module.finrank ℝ E := by ring
end DeGiorgi
