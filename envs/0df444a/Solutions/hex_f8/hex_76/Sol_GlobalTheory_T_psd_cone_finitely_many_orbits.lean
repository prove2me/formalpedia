-- Prove2me | solution 1 for GlobalTheory.T.psd_cone_finitely_many_orbits
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-17T22:34:41.412838+00:00
-- url     : https://prove2.me/submissions/855933bf-a415-4ff6-8ec2-ce8d4d876a58

import Mathlib
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_11.hex_fc.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_PsdConeFinitelyManyOrbits
import Definitions.hex_de.hex_38.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_PsdConeFinitelyManyOrbitsStatement
import Theorems.hex_29.hex_b4.Thm_GlobalTheory_CompanionTheory_Ar_Fan_exists_vorFun_cells


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell GlobalTheory.CompanionTheory.Ar.Fan
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDedekindDomain O] [CharZero O] [Module.Finite ℤ O] (bar : O → O) (g : ℕ), (∀ (Y : Type) [AddCommGroup Y] [Module O Y] [Module.Finite O Y] [Module.Projective O Y], HasRedCover bar Y) → ∀ (X : Type) [AddCommGroup X] [Module O X] [Module.Finite O X] [Module.Projective O X], ∃ S : Set (LinearMap.BilinForm ℤ X), S.Finite ∧ ∀ B ∈ psdCone bar X, ∃ (e : X ≃ₗ[O] X) (m : ℕ) (γ : Fin m → LinearMap.BilinForm ℤ X) (c : Fin m → ℝ), IsCell bar (vorFun O g) γ ∧ (∀ i, γ i ∈ S) ∧ (∀ i, 0 ≤ c i) ∧ pullR e.toLinearMap B = ∑ i, c i • toReal (γ i) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Fan.exists_vorFun_cells | exact GlobalTheory.CompanionTheory.Ar.Fan.exists_vorFun_cells | (intros; apply GlobalTheory.CompanionTheory.Ar.Fan.exists_vorFun_cells <;> assumption)
end _root_.GlobalTheory.T
