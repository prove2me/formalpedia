-- Prove2me | solution 1 for LinearMap.courantFischerMinMax_finrank
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:44:33.146794+00:00
-- url     : https://prove2.me/submissions/2528a5c9-a6f1-48a0-b12d-45ebfeba3b99

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Theorems.hex_55.hex_7c.Thm_LinearMap_maxRayleighQuotientOn_top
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
    (T : E →ₗ[𝕜] E) :
    courantFischerMinMax T (finrank 𝕜 E) =
      ⨆ x : { x : E // x ≠ 0 }, rayleighQuotient T x := by
  haveI : Nonempty { U : Submodule 𝕜 E // finrank 𝕜 U = finrank 𝕜 E } :=
    ⟨⟨⊤, by rw [finrank_top]⟩⟩
  unfold courantFischerMinMax
  apply le_antisymm
  · have hbd :
        BddBelow (Set.range fun U : { U : Submodule 𝕜 E // finrank 𝕜 U = finrank 𝕜 E } =>
          maxRayleighQuotientOn T U) := by
      refine ⟨⨆ x : { x : E // x ≠ 0 }, rayleighQuotient T x, ?_⟩
      rintro _ ⟨U, rfl⟩
      change (⨆ x : { x : E // x ≠ 0 }, rayleighQuotient T x) ≤
        maxRayleighQuotientOn T (U : Submodule 𝕜 E)
      have hU : (U : Submodule 𝕜 E) = ⊤ :=
        Submodule.eq_top_of_finrank_eq U.property
      rw [hU, maxRayleighQuotientOn_top]
    simpa [maxRayleighQuotientOn_top] using
      (ciInf_le hbd ⟨⊤, by rw [finrank_top]⟩)
  · refine le_ciInf fun U => ?_
    change (⨆ x : { x : E // x ≠ 0 }, rayleighQuotient T x) ≤
      maxRayleighQuotientOn T (U : Submodule 𝕜 E)
    have hU : (U : Submodule 𝕜 E) = ⊤ :=
      Submodule.eq_top_of_finrank_eq U.property
    rw [hU, maxRayleighQuotientOn_top]
end LinearMap
