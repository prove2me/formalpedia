-- Prove2me | solution 1 for Submodule.exists_span_singleton_eq_of_finrank_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:10:31.44316+00:00
-- url     : https://prove2.me/submissions/2aa62651-c130-48f0-a9bb-e3d103237191

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer

set_option autoImplicit false
open Module
noncomputable section
open Submodule
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [FiniteDimensional 𝕜 E]
namespace Submodule
theorem _root_.solution (U : Submodule 𝕜 E)
    (hU : finrank 𝕜 U = 1) :
    ∃ x : E, x ∈ U ∧ x ≠ 0 ∧ 𝕜 ∙ x = U := by
  have hU_ne : U ≠ ⊥ := by
    rw [← Submodule.one_le_finrank_iff, hU]
  obtain ⟨x, hxU, hx0⟩ := (Submodule.ne_bot_iff U).mp hU_ne
  have hspan_le : 𝕜 ∙ x ≤ U := by
    rw [Submodule.span_singleton_le_iff_mem]
    exact hxU
  have hspan_eq : 𝕜 ∙ x = U :=
    Submodule.eq_of_le_of_finrank_eq hspan_le (by rw [finrank_span_singleton hx0, hU])
  exact ⟨x, hxU, hx0, hspan_eq⟩
end Submodule
