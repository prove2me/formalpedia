-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.QuotModel.quotEquiv_refl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:03:00.959435+00:00
-- url     : https://prove2.me/submissions/9682480b-a205-43b1-80ce-e628b4a7de91

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_38.hex_f6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatFamilyLineFamZero
import Theorems.hex_4b.hex_f8.Thm_GlobalTheory_CompanionTheory_Ar_Num_QuotModel_mem_idGraph
import Theorems.hex_19.hex_3a.Thm_GlobalTheory_CompanionTheory_Ar_Num_QuotModel_isQuotHom_idGraph

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.QuotModel
open ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles GlobalTheory.CompanionTheory.Ar.Num
variable {o : Type*} [CommRing o] {Ω : Type*} [Field Ω] [Algebra o Ω]
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {V V₁ V₂ : Type*} [AddCommGroup V] [Module Ω V] [AddCommGroup V₁] [Module Ω V₁]
  [AddCommGroup V₂] [Module Ω V₂]
namespace GlobalTheory.CompanionTheory.Ar.Num.QuotModel
theorem _root_.solution {x : (Σ k, ι k) → Ω} {A A' : (∀ k, ι k) → AddSubgroup V}
    (hA : IsLatFamily o x A) (hA' : IsLatFamily o x A') (h : ∀ s, A' s ≤ A s) :
    QuotEquiv o x A A' A A' := by
  refine ⟨_, isQuotHom_idGraph hA hA' h h (fun _ => le_rfl) fun _ => le_rfl,
    fun s _ => ⟨fun v h => ?_, fun c hc => ⟨c, ?_⟩⟩⟩
  · simpa using (mem_idGraph.1 h).2
  · simp [mem_idGraph, hc]
end GlobalTheory.CompanionTheory.Ar.Num.QuotModel
