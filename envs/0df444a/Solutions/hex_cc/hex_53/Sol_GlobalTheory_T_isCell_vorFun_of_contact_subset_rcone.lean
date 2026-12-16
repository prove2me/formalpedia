-- Prove2me | solution 1 for GlobalTheory.T.isCell_vorFun_of_contact_subset_rcone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:34:36.840318+00:00
-- url     : https://prove2.me/submissions/a685663c-c10a-4051-acf8-4eaef76dba9b

import Mathlib
import Definitions.hex_9e.hex_d8.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_MemConeOfModTwoLift
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_79.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_MemConeOfModTwoLiftStatement
import Theorems.hex_3b.hex_f4.Thm_GlobalTheory_CompanionTheory_Ar_Fan_isCell_vorFun_of_contact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell GlobalTheory.CompanionTheory.Ar.Fan
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDedekindDomain O] [CharZero O] [Module.Finite ℤ O] (bar : O → O) (g : ℕ) (X : Type) [AddCommGroup X] [Module O X] [Module.Finite O X] [Module.Projective O X] (n : ℕ) (r : (Fin n → ℤ) →ₗ[ℤ] X) (a : (Fin n → ZMod (1 + 1)) → Fin n → ℤ), Function.Surjective r → (∀ y, redV 1 (a y) = y) → ∀ (m : ℕ) (γ : Fin m → LinearMap.BilinForm ℤ X), (∀ i, γ i ∈ balForms bar X) → (∀ i y, 0 ≤ γ i y y) → (∀ i, toReal (γ i) ∈ contact bar fun y => r (a y)) → (contact bar fun y => r (a y)) ⊆ rcone γ → IsCell bar (vorFun O g) γ := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Fan.isCell_vorFun_of_contact | exact GlobalTheory.CompanionTheory.Ar.Fan.isCell_vorFun_of_contact | (intros; apply GlobalTheory.CompanionTheory.Ar.Fan.isCell_vorFun_of_contact <;> assumption)
end _root_.GlobalTheory.T
