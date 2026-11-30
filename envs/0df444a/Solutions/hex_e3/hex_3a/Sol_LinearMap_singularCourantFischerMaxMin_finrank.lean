-- Prove2me | solution 1 for LinearMap.singularCourantFischerMaxMin_finrank
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:26:27.562971+00:00
-- url     : https://prove2.me/submissions/260191ed-16af-451f-849e-e6d10a0fc2c9

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Theorems.hex_1e.hex_4d.Thm_LinearMap_minSingularQuotientOn_top
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
attribute [local simp] Matrix.singularValues_toEuclideanLin



set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
namespace LinearMap
theorem _root_.solution [FiniteDimensional 𝕜 E] [Nontrivial E]
    (T : E →ₗ[𝕜] F) :
    singularCourantFischerMaxMin T (finrank 𝕜 E) =
      ⨅ x : { x : E // x ≠ 0 }, singularQuotient T x := by
  haveI : Nonempty { U : Submodule 𝕜 E // finrank 𝕜 U = finrank 𝕜 E } :=
    ⟨⟨⊤, by rw [finrank_top]⟩⟩
  unfold singularCourantFischerMaxMin
  apply le_antisymm
  · refine ciSup_le fun U => ?_
    change minSingularQuotientOn T (U : Submodule 𝕜 E) ≤
      ⨅ x : { x : E // x ≠ 0 }, singularQuotient T x
    have hU : (U : Submodule 𝕜 E) = ⊤ :=
      Submodule.eq_top_of_finrank_eq U.property
    rw [hU, minSingularQuotientOn_top]
  · have hbd :
        BddAbove (Set.range fun U : { U : Submodule 𝕜 E // finrank 𝕜 U = finrank 𝕜 E } =>
          minSingularQuotientOn T U) := by
      refine ⟨⨅ x : { x : E // x ≠ 0 }, singularQuotient T x, ?_⟩
      rintro _ ⟨U, rfl⟩
      change minSingularQuotientOn T (U : Submodule 𝕜 E) ≤
        ⨅ x : { x : E // x ≠ 0 }, singularQuotient T x
      have hU : (U : Submodule 𝕜 E) = ⊤ :=
        Submodule.eq_top_of_finrank_eq U.property
      rw [hU, minSingularQuotientOn_top]
    simpa [minSingularQuotientOn_top] using
      (le_ciSup hbd ⟨⊤, by rw [finrank_top]⟩)
end LinearMap
