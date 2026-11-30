-- Prove2me | solution 1 for LinearMap.eckartYoungMirsky_opNorm_rank_le_attained
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:50:00.012423+00:00
-- url     : https://prove2.me/submissions/2131f6d8-5bb2-44f8-94c5-f5c9b5b178fc

import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Definitions.hex_69.hex_85.Def_SLT_MatrixInfra_EYM
import Theorems.hex_d4.hex_d7.Thm_LinearMap_finrank_range_eckartYoungMirskyApproximant_le
import Theorems.hex_fd.hex_80.Thm_LinearMap_eckartYoungMirsky_opNorm_lower_bound
import Theorems.hex_ad.hex_13.Thm_LinearMap_eckartYoungMirskyApproximant_opNorm_error_eq

set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
namespace LinearMap
theorem _root_.solution
    (T : E →ₗ[𝕜] F) {n k : ℕ} (hn : finrank 𝕜 E = n) (hk : k < n) :
    ∃ B : E →ₗ[𝕜] F,
      finrank 𝕜 B.range ≤ k ∧
        ‖(T - B).toContinuousLinearMap‖ = T.singularValues k ∧
          ∀ C : E →ₗ[𝕜] F, finrank 𝕜 C.range ≤ k →
            T.singularValues k ≤ ‖(T - C).toContinuousLinearMap‖ := by
  refine ⟨T.eckartYoungMirskyApproximant hn (Nat.le_of_lt hk), ?_, ?_, ?_⟩
  · exact finrank_range_eckartYoungMirskyApproximant_le T hn (Nat.le_of_lt hk)
  · exact eckartYoungMirskyApproximant_opNorm_error_eq T hn hk
  · intro C hC
    exact eckartYoungMirsky_opNorm_lower_bound T C hn hk hC
end LinearMap
