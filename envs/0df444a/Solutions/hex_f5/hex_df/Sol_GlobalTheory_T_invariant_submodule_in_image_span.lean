-- Prove2me | solution 1 for GlobalTheory.T.invariant_submodule_in_image_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:28:24.990133+00:00
-- url     : https://prove2.me/submissions/1afc6a73-bde5-478b-8d40-6be8881865ba

import Mathlib
import Definitions.hex_a2.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantSubmoduleInImageSpan
import Mathlib
import Definitions.hex_74.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLocType
import Definitions.hex_86.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantSubmoduleInImageSpanStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_78.hex_cb.Thm_GlobalTheory_mem_span_equivariant_into_of_mem_imgSpan


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (G U W : Type) [Group G] [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ G U) (ρ : Representation ℂ G W), π.IsIrreducible →
    ∀ M : Submodule ℂ W, (∀ g, ∀ w ∈ M, ρ g w ∈ M) → ∀ w ∈ M, w ∈ GlobalTheory.LocTypeGood.imgSpan π ρ →
      w ∈ Submodule.span ℂ {y | ∃ T : U →ₗ[ℂ] W, (∀ g, T ∘ₗ π g = ρ g ∘ₗ T) ∧ (∀ u, T u ∈ M) ∧ ∃ u, y = T u} := by
  first | exact @GlobalTheory.mem_span_equivariant_into_of_mem_imgSpan | exact GlobalTheory.mem_span_equivariant_into_of_mem_imgSpan | (intros; apply GlobalTheory.mem_span_equivariant_into_of_mem_imgSpan <;> assumption)
end _root_.GlobalTheory.T
