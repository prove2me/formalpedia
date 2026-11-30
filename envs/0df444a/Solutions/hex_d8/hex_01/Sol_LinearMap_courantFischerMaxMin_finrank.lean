-- Prove2me | solution 1 for LinearMap.courantFischerMaxMin_finrank
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:44:25.470465+00:00
-- url     : https://prove2.me/submissions/1ad13c92-d1e3-47f0-8f70-2e7296c92224

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Theorems.hex_e4.hex_a8.Thm_LinearMap_minRayleighQuotientOn_top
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
    courantFischerMaxMin T (finrank 𝕜 E) =
      ⨅ x : { x : E // x ≠ 0 }, rayleighQuotient T x := by
  haveI : Nonempty { U : Submodule 𝕜 E // finrank 𝕜 U = finrank 𝕜 E } :=
    ⟨⟨⊤, by rw [finrank_top]⟩⟩
  unfold courantFischerMaxMin
  apply le_antisymm
  · refine ciSup_le fun U => ?_
    change minRayleighQuotientOn T (U : Submodule 𝕜 E) ≤
      ⨅ x : { x : E // x ≠ 0 }, rayleighQuotient T x
    have hU : (U : Submodule 𝕜 E) = ⊤ :=
      Submodule.eq_top_of_finrank_eq U.property
    rw [hU, minRayleighQuotientOn_top]
  · have hbd :
        BddAbove (Set.range fun U : { U : Submodule 𝕜 E // finrank 𝕜 U = finrank 𝕜 E } =>
          minRayleighQuotientOn T U) := by
      refine ⟨⨅ x : { x : E // x ≠ 0 }, rayleighQuotient T x, ?_⟩
      rintro _ ⟨U, rfl⟩
      change minRayleighQuotientOn T (U : Submodule 𝕜 E) ≤
        ⨅ x : { x : E // x ≠ 0 }, rayleighQuotient T x
      have hU : (U : Submodule 𝕜 E) = ⊤ :=
        Submodule.eq_top_of_finrank_eq U.property
      rw [hU, minRayleighQuotientOn_top]
    simpa [minRayleighQuotientOn_top] using
      (le_ciSup hbd ⟨⊤, by rw [finrank_top]⟩)
end LinearMap
