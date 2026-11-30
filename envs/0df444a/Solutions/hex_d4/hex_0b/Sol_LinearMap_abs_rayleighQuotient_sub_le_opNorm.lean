-- Prove2me | solution 1 for LinearMap.abs_rayleighQuotient_sub_le_opNorm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:51:38.47541+00:00
-- url     : https://prove2.me/submissions/b2071a10-0a31-4c4f-8582-a8281db62690

import Definitions.hex_69.hex_85.Def_SLT_MatrixInfra_EYM
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Definitions.hex_a9.hex_98.Def_SLT_MatrixInfra_Perturb
import Theorems.hex_1a.hex_99.Thm_LinearMap_rayleighQuotient_sub
import Theorems.hex_3c.hex_3d.Thm_LinearMap_rayleighQuotient_toContinuousLinearMap


set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
variable [FiniteDimensional 𝕜 E]
namespace LinearMap
theorem _root_.solution (A B : E →ₗ[𝕜] E) (x : E) :
    |rayleighQuotient A x - rayleighQuotient B x| ≤
      ‖(A - B).toContinuousLinearMap‖ := by
  rw [← rayleighQuotient_sub]
  rw [(A - B).rayleighQuotient_toContinuousLinearMap x]
  exact (A - B).toContinuousLinearMap.rayleighQuotient_le_norm x
end LinearMap
