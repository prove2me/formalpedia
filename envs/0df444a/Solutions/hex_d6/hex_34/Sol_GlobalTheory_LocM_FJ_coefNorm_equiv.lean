-- Prove2me | solution 1 for GlobalTheory.LocM.FJ.coefNorm_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:46:15.664272+00:00
-- url     : https://prove2.me/submissions/fe25dbe5-5aa5-4a66-b6a1-18a7cf2a8ac8

import Mathlib
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_ea.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonnegAdmissibleIffPositiveDefinite
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.FJ
variable {L L' : Type} [AddCommGroup L] [AddCommGroup L'] {K : Type} [NormedField K]
variable {P : Set L} {Val : L → LaurentSeries K → Prop} {χ : Module.Dual ℤ L}
namespace GlobalTheory.LocM.FJ
theorem _root_.solution (ε : L ≃ₗ[ℤ] L') {P' : Set L'} {Val' : L' → LaurentSeries K → Prop} (hP : ∀ γ, ε γ ∈ P' ↔ γ ∈ P)
    (hV : ∀ γ r, Val' (ε γ) r ↔ Val γ r) (χ' : Module.Dual ℤ L') :
    coefNorm P Val (ε.dualMap χ') = coefNorm P' Val' χ' := by
  have hN : ∀ ψ : Module.Dual ℤ L', Nonneg P (ε.dualMap ψ) ↔ Nonneg P' ψ := fun ψ =>
    ⟨fun h γ hγ => by
      obtain ⟨γ, rfl⟩ := ε.surjective γ
      exact h γ ((hP γ).1 hγ), fun h γ hγ => h _ ((hP γ).2 hγ)⟩
  have hI : ∀ γ, Isolates P γ (ε.dualMap χ') ↔ Isolates P' (ε γ) χ' := fun γ =>
    and_congr (hP γ).symm (and_congr (hN _) ⟨fun h ψ hψ e => ε.dualMap.injective (h _ ((hN ψ).2 hψ) e), fun h ψ hψ e => by
      obtain ⟨ψ, rfl⟩ := ε.dualMap.surjective ψ
      rw [h ψ ((hN ψ).1 hψ) e]⟩)
  refine congrArg sSup (Set.ext fun x => ⟨?_, ?_⟩)
  · rintro ⟨γ, r, h₁, h₂, rfl⟩
    exact ⟨ε γ, r, (hI γ).1 h₁, (hV γ r).2 h₂, rfl⟩
  · rintro ⟨γ, r, h₁, h₂, rfl⟩
    obtain ⟨γ, rfl⟩ := ε.surjective γ
    exact ⟨γ, r, (hI γ).2 h₁, (hV γ r).1 h₂, rfl⟩
end GlobalTheory.LocM.FJ
