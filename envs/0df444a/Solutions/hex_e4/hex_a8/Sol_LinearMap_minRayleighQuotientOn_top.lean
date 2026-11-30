-- Prove2me | solution 1 for LinearMap.minRayleighQuotientOn_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:43:48.6685+00:00
-- url     : https://prove2.me/submissions/4259b60d-556d-40bd-8b67-736a9a7d6889

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Theorems.hex_4a.hex_ef.Thm_LinearMap_bddBelow_range_rayleighQuotient
import Theorems.hex_32.hex_07.Thm_LinearMap_bddBelow_range_rayleighQuotientOn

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
    minRayleighQuotientOn T (⊤ : Submodule 𝕜 E) =
      ⨅ x : { x : E // x ≠ 0 }, rayleighQuotient T x := by
  haveI : Nonempty { x : E // x ≠ 0 } := by
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    exact ⟨⟨x, hx⟩⟩
  haveI : Nonempty { x : (⊤ : Submodule 𝕜 E) // (x : E) ≠ 0 } := by
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    exact ⟨⟨⟨x, trivial⟩, hx⟩⟩
  unfold minRayleighQuotientOn
  apply le_antisymm
  · refine le_ciInf fun x => ?_
    exact ciInf_le (bddBelow_range_rayleighQuotientOn T (⊤ : Submodule 𝕜 E))
      ⟨⟨(x : E), trivial⟩, x.property⟩
  · refine le_ciInf fun x => ?_
    exact ciInf_le (bddBelow_range_rayleighQuotient T) ⟨(x : E), x.property⟩
end LinearMap
