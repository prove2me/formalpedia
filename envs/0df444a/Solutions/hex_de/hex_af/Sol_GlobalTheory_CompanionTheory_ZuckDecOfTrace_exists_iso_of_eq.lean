-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ZuckDecOfTrace.exists_iso_of_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T03:34:02.380582+00:00
-- url     : https://prove2.me/submissions/5575e38d-6442-4399-9094-7dd8f1bc59ef

import Mathlib
import Definitions.hex_a2.hex_65.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_IsSimpleFam
import Definitions.hex_66.hex_24.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_DecompositionOfTrace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory.Zuck BranchingSupport Matrix Finset
open scoped InnerProductSpace Kronecker
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ZuckDecOfTrace
universe u
variable {O : Type u} {N : O → Type} [∀ o, AddCommGroup (N o)] [∀ o, Module ℂ (N o)]
  {Hom : ∀ a b, (N a →ₗ[ℂ] N b) → Prop}
namespace GlobalTheory.CompanionTheory.ZuckDecOfTrace
theorem _root_.solution (hc : IsLinCat N Hom) {a b : O} (h : a = b) :
    ∃ (θ : N a →ₗ[ℂ] N b) (θ' : N b →ₗ[ℂ] N a), Hom a b θ ∧ Hom b a θ' ∧ θ ∘ₗ θ' = LinearMap.id ∧
      θ' ∘ₗ θ = LinearMap.id := by
  subst h
  exact ⟨LinearMap.id, LinearMap.id, hc.id a, hc.id a, rfl, rfl⟩
end GlobalTheory.CompanionTheory.ZuckDecOfTrace
