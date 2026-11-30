-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagBun.Twist.exists_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:49:55.205816+00:00
-- url     : https://prove2.me/submissions/a53ffc7a-31f5-4a3e-aa88-59222749809e

import Mathlib
import Definitions.hex_4e.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordTieCompEquiv
import Definitions.hex_b2.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsTwistedGenerators

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Twist
open AlgebraicGeometry CategoryTheory
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {κ : Type} {x : κ → Ω}
variable {E : Type} [AddCommGroup E] [Module Ω E]
namespace GlobalTheory.CompanionTheory.Ar.FlagBun.Twist
theorem _root_.solution {r : ℕ} {b : Fin r → E} (hb : LinearIndependent Ω b) :
    ∃ β : Fin r → Module.Dual Ω E, ∀ k l, β k (b l) = if k = l then 1 else 0 := by
  classical
  have : ∀ k : Fin r, ∃ g : Module.Dual Ω E, ∀ l, g (b l) = if k = l then 1 else 0 := fun k => by
    obtain ⟨g, hg⟩ := LinearMap.exists_extend ((Finsupp.lapply k : (Fin r →₀ Ω) →ₗ[Ω] Ω) ∘ₗ hb.repr)
    refine ⟨g, fun l => ?_⟩
    have hm : b l ∈ Submodule.span Ω (Set.range b) := Submodule.subset_span ⟨l, rfl⟩
    have := LinearMap.congr_fun hg ⟨b l, hm⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, Finsupp.lapply_apply] at this
    rw [this, hb.repr_eq_single l ⟨b l, hm⟩ rfl, Finsupp.single_apply]
    simp [eq_comm]
  choose β hβ using this
  exact ⟨β, hβ⟩
end GlobalTheory.CompanionTheory.Ar.FlagBun.Twist
