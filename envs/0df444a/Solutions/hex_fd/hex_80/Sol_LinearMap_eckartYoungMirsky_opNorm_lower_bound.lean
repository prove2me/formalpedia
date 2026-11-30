-- Prove2me | solution 1 for LinearMap.eckartYoungMirsky_opNorm_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:48:37.763752+00:00
-- url     : https://prove2.me/submissions/a60976cc-84cd-4fe0-9da7-5c5c98502d0a

import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Definitions.hex_69.hex_85.Def_SLT_MatrixInfra_EYM
import Theorems.hex_44.hex_c7.Thm_LinearMap_IsSymmetric_finrank_leadingEigenSubspace
import Theorems.hex_c8.hex_1b.Thm_LinearMap_singularValues_le_singularQuotient_of_mem_gram_leadingEigenSubspace
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
import Theorems.hex_89.hex_ba.Thm_Submodule_exists_ne_zero_mem_inf_of_finrank_lt_add_finrank
attribute [local simp] Matrix.singularValues_toEuclideanLin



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
    (hB : finrank 𝕜 B.range ≤ k) :
    T.singularValues k ≤ ‖(T - B).toContinuousLinearMap‖ := by
  let i : Fin n := ⟨k, hk⟩
  let L : Submodule 𝕜 E :=
    T.isSymmetric_adjoint_comp_self.leadingEigenSubspace hn (Nat.succ_le_of_lt i.2)
  have hLdim : finrank 𝕜 L = k + 1 := by
    simpa [L, i] using
      T.isSymmetric_adjoint_comp_self.finrank_leadingEigenSubspace hn
        (Nat.succ_le_of_lt i.2)
  have hkerdim : finrank 𝕜 B.ker = n - finrank 𝕜 B.range := by
    have h := B.finrank_range_add_finrank_ker
    rw [hn] at h
    omega
  have hinter :
      finrank 𝕜 E < finrank 𝕜 L + finrank 𝕜 B.ker := by
    rw [hn, hLdim, hkerdim]
    omega
  obtain ⟨x, hxL, hxker, hx0⟩ :=
    Submodule.exists_ne_zero_mem_inf_of_finrank_lt_add_finrank L B.ker hinter
  have hsing_le : T.singularValues k ≤ singularQuotient T x := by
    simpa [i] using
      singularValues_le_singularQuotient_of_mem_gram_leadingEigenSubspace T hn i
        (by simpa [L] using hxL) hx0
  have hquot_le : singularQuotient T x ≤ ‖(T - B).toContinuousLinearMap‖ := by
    unfold singularQuotient
    have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hTx : T x = (T - B) x := by
      simp [LinearMap.sub_apply, LinearMap.mem_ker.mp hxker]
    rw [hTx]
    exact (div_le_iff₀ hxnorm).mpr ((T - B).toContinuousLinearMap.le_opNorm x)
  exact hsing_le.trans hquot_le
end LinearMap
