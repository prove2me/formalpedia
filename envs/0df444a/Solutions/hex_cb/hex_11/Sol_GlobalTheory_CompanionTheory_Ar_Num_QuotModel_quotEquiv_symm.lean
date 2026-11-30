-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.QuotModel.quotEquiv_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:56:57.807201+00:00
-- url     : https://prove2.me/submissions/1e04d0b5-f2c7-4f67-b41f-c1dfb99f2a63

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_38.hex_f6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatFamilyLineFamZero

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
    {B B' : (∀ k, ι k) → AddSubgroup V₁} (h : QuotEquiv o x A A' B B') :
    QuotEquiv o x B B' A A' := by
  obtain ⟨Γ, ⟨hΓ, h1⟩, h2⟩ := h
  refine ⟨fun s => (Γ s).comap (AddEquiv.prodComm : V₁ × V ≃+ V × V₁).toAddMonoidHom,
    ⟨⟨fun s hs a ha ⟨w, v⟩ h => hΓ.1 s hs a ha (v, w) h,
      fun s t hs ht ⟨w, v⟩ h => hΓ.2 s t hs ht (v, w) h⟩, fun s hs => ⟨fun w v h => ?_, ?_, ?_, ?_⟩⟩,
    fun s hs => ⟨fun w h => ?_, ?_⟩⟩
  · exact ((h1 s hs).1 v w h).symm
  · exact (h2 s hs).2
  · exact fun v => ⟨(h2 s hs).1 v, (h1 s hs).2.2.2 v⟩
  · exact fun w hw => ((h1 s hs).2.2.1 w).2 hw
  · exact ((h1 s hs).2.2.1 w).1 h
  · exact (h1 s hs).2.1
end GlobalTheory.CompanionTheory.Ar.Num.QuotModel
