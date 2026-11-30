-- Prove2me | solution 1 for LinearMap.eckartYoungMirsky_opNorm_lower_bound_of_finrank_range_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:49:22.957859+00:00
-- url     : https://prove2.me/submissions/9bfd664a-6775-45e1-b3dc-73c6c5b3216e

import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Definitions.hex_69.hex_85.Def_SLT_MatrixInfra_EYM
import Theorems.hex_fd.hex_80.Thm_LinearMap_eckartYoungMirsky_opNorm_lower_bound

set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
namespace LinearMap
theorem _root_.solution
    (T B : E →ₗ[𝕜] F) {n k : ℕ} (hn : finrank 𝕜 E = n) (hk : k < n)
    (hB : finrank 𝕜 B.range = k) :
    T.singularValues k ≤ ‖(T - B).toContinuousLinearMap‖ :=
  eckartYoungMirsky_opNorm_lower_bound T B hn hk hB.le
end LinearMap
