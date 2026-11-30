-- Prove2me | solution 1 for LinearMap.singularValues_sub_le_opNorm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:53:05.310152+00:00
-- url     : https://prove2.me/submissions/23f7364c-9509-48e2-9a41-8304a0eaa9fd

import Definitions.hex_69.hex_85.Def_SLT_MatrixInfra_EYM
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Definitions.hex_a9.hex_98.Def_SLT_MatrixInfra_Perturb
import Theorems.hex_fd.hex_80.Thm_LinearMap_eckartYoungMirsky_opNorm_lower_bound
import Theorems.hex_e1.hex_cf.Thm_LinearMap_eckartYoungMirsky_opNorm_rank_le_attained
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
variable [FiniteDimensional 𝕜 F]
namespace LinearMap
theorem _root_.solution
    (A B : E →ₗ[𝕜] F) {n : ℕ} (hn : finrank 𝕜 E = n) (i : Fin n) :
    A.singularValues i - B.singularValues i ≤ ‖(A - B).toContinuousLinearMap‖ := by
  obtain ⟨C, hCrank, hCerr, _⟩ :=
    eckartYoungMirsky_opNorm_rank_le_attained B hn i.2
  have hA_lower :
      A.singularValues i ≤ ‖(A - C).toContinuousLinearMap‖ :=
    eckartYoungMirsky_opNorm_lower_bound A C hn i.2 hCrank
  have htri :
      ‖(A - C).toContinuousLinearMap‖ ≤
        ‖(A - B).toContinuousLinearMap‖ + ‖(B - C).toContinuousLinearMap‖ := by
    have hdecomp :
        (A - C).toContinuousLinearMap =
          (A - B).toContinuousLinearMap + (B - C).toContinuousLinearMap := by
      ext x
      simp [sub_eq_add_neg, add_assoc]
    rw [hdecomp]
    exact norm_add_le _ _
  nlinarith
end LinearMap
