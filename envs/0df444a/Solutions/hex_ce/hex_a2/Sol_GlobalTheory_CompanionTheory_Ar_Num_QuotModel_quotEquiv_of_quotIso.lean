-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.QuotModel.quotEquiv_of_quotIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:56:20.967562+00:00
-- url     : https://prove2.me/submissions/fdeaa63d-d3b1-48f8-8d0a-18836dd24556

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_38.hex_f6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatFamilyLineFamZero
import Theorems.hex_31.hex_6b.Thm_GlobalTheory_CompanionTheory_Ar_Num_QuotModel_isLatFamily_lat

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
theorem _root_.solution {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra O Ω] {x : (Σ k, ι k) → Ω} {N N₁ : ℕ} {E E' : ChartBundle O (mseg x) N V}
    {F F' : ChartBundle O (mseg x) N₁ V₁} (h : QuotIso O x E E' F F') :
    QuotEquiv O x E.lat E'.lat F.lat F'.lat := by
  obtain ⟨P, hP⟩ := h
  refine ⟨P.lat, ⟨isLatFamily_lat P, fun s hs => ?_⟩, fun s hs => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hP s hs
    exact ⟨fun v w h => ⟨(h2 v).1 ⟨w, h⟩, (h4 w).1 ⟨v, h⟩⟩, fun v hv => (h2 v).2 hv, h3,
      fun v hv => (h1 v).2 hv⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hP s hs
    exact ⟨fun v h => (h1 v).1 h, fun w hw => (h4 w).2 hw⟩
end GlobalTheory.CompanionTheory.Ar.Num.QuotModel
