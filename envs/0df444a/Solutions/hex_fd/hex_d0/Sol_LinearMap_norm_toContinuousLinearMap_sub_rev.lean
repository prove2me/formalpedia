-- Prove2me | solution 1 for LinearMap.norm_toContinuousLinearMap_sub_rev
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:25:04.049373+00:00
-- url     : https://prove2.me/submissions/e7d4914c-8e75-42f5-a455-35526537b139

import Definitions.hex_69.hex_85.Def_SLT_MatrixInfra_EYM
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Definitions.hex_a9.hex_98.Def_SLT_MatrixInfra_Perturb
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
attribute [local simp] Matrix.singularValues_toEuclideanLin



set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
variable [FiniteDimensional 𝕜 E]
namespace LinearMap
theorem _root_.solution (A B : E →ₗ[𝕜] F) :
    ‖(B - A).toContinuousLinearMap‖ = ‖(A - B).toContinuousLinearMap‖ := by
  have hneg : (B - A).toContinuousLinearMap = -(A - B).toContinuousLinearMap := by
    ext x
    simp [sub_eq_add_neg]
  rw [hneg, norm_neg]
end LinearMap
