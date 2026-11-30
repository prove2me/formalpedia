-- Prove2me | solution 1 for LinearMap.singularValues_le_singularQuotient_of_mem_gram_leadingEigenSubspace
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:47:08.332003+00:00
-- url     : https://prove2.me/submissions/8fe65aa1-2584-49e9-9a0c-a939fe83903b

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Theorems.hex_b2.hex_40.Thm_LinearMap_sq_singularQuotient_eq_rayleighQuotient_adjoint_comp_self
import Theorems.hex_64.hex_22.Thm_LinearMap_IsSymmetric_eigenvalues_le_rayleighQuotient_of_mem_leadingEigenSubspace
import Theorems.hex_48.hex_df.Thm_Matrix_sq_singularValues_fin


set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
namespace LinearMap
theorem _root_.solution
    [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
    (T : E →ₗ[𝕜] F) {n : ℕ} (hn : finrank 𝕜 E = n) (i : Fin n)
    {x : E}
    (hx : x ∈ T.isSymmetric_adjoint_comp_self.leadingEigenSubspace hn (Nat.succ_le_of_lt i.2))
    (hx0 : x ≠ 0) :
    T.singularValues i ≤ singularQuotient T x := by
  have hsq : T.singularValues i ^ 2 ≤ singularQuotient T x ^ 2 := by
    calc
      T.singularValues i ^ 2 =
          T.isSymmetric_adjoint_comp_self.eigenvalues hn i := by
        rw [T.sq_singularValues_fin hn i]
      _ ≤ rayleighQuotient (LinearMap.adjoint T ∘ₗ T) x :=
        T.isSymmetric_adjoint_comp_self.eigenvalues_le_rayleighQuotient_of_mem_leadingEigenSubspace
          hn i hx hx0
      _ = singularQuotient T x ^ 2 := by
        rw [← sq_singularQuotient_eq_rayleighQuotient_adjoint_comp_self T x]
  exact le_of_sq_le_sq hsq (by unfold singularQuotient; positivity)
end LinearMap
