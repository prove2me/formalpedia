-- Prove2me | solution 1 for LinearMap.bddAbove_range_singularQuotient
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:11:12.645151+00:00
-- url     : https://prove2.me/submissions/01303a6b-d221-4295-9c43-77a2558fce9e

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer

set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
namespace LinearMap
theorem _root_.solution [FiniteDimensional 𝕜 E]
    (T : E →ₗ[𝕜] F) :
    BddAbove (Set.range fun x : { x : E // x ≠ 0 } => singularQuotient T x) := by
  refine ⟨‖T.toContinuousLinearMap‖, ?_⟩
  rintro _ ⟨x, rfl⟩
  unfold singularQuotient
  have hx : 0 < ‖(x : E)‖ := norm_pos_iff.mpr x.property
  exact (div_le_iff₀ hx).mpr (T.toContinuousLinearMap.le_opNorm (x : E))
end LinearMap
