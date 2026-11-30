-- Prove2me | solution 1 for LinearMap.minRayleighQuotientOn_le_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:24:31.827771+00:00
-- url     : https://prove2.me/submissions/7785a305-84c7-401b-a4c5-e47079275b56

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Theorems.hex_32.hex_07.Thm_LinearMap_bddBelow_range_rayleighQuotientOn

set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
namespace LinearMap
theorem _root_.solution [FiniteDimensional 𝕜 E]
    (T : E →ₗ[𝕜] E) {U : Submodule 𝕜 E} {x : E} (hxU : x ∈ U) (hx0 : x ≠ 0) :
    minRayleighQuotientOn T U ≤ rayleighQuotient T x := by
  exact ciInf_le (bddBelow_range_rayleighQuotientOn T U) ⟨⟨x, hxU⟩, hx0⟩
end LinearMap
