-- Prove2me | solution 1 for LinearMap.finrank_range_eckartYoungMirskyApproximant_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:12:16.284154+00:00
-- url     : https://prove2.me/submissions/10f80870-3f5a-434e-aa92-854c09308ea3

import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Definitions.hex_69.hex_85.Def_SLT_MatrixInfra_EYM
import Theorems.hex_44.hex_c7.Thm_LinearMap_IsSymmetric_finrank_leadingEigenSubspace


set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
namespace LinearMap
theorem _root_.solution
    (T : E →ₗ[𝕜] F) {n k : ℕ} (hn : finrank 𝕜 E = n) (hk : k ≤ n) :
    finrank 𝕜 (T.eckartYoungMirskyApproximant hn hk).range ≤ k := by
  let L : Submodule 𝕜 E := T.isSymmetric_adjoint_comp_self.leadingEigenSubspace hn hk
  haveI : CompleteSpace L := FiniteDimensional.complete 𝕜 L
  unfold eckartYoungMirskyApproximant
  change finrank 𝕜 (LinearMap.range (T.comp ((L.starProjection : E →L[𝕜] E) : E →ₗ[𝕜] E))) ≤ k
  rw [LinearMap.range_comp, Submodule.range_starProjection]
  exact (Submodule.finrank_map_le T L).trans_eq
    (T.isSymmetric_adjoint_comp_self.finrank_leadingEigenSubspace hn hk)
end LinearMap
