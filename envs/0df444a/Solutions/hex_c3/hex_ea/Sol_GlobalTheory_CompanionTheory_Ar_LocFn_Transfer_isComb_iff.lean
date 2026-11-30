-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LocFn.Transfer.isComb_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:43:24.413794+00:00
-- url     : https://prove2.me/submissions/1aa7dd90-eeea-441a-bc86-1144d4041b1c

import Mathlib
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAtVNeBot
import Definitions.hex_e6.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_RulInst
import Definitions.hex_e3.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StableEig
import Definitions.hex_b9.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StableEigenTangentsPullback
import Theorems.hex_c9.hex_2e.Thm_GlobalTheory_CompanionTheory_Ar_LocFn_Transfer_eps_left_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.LocFn
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LocFn GlobalTheory.CompanionTheory.Ar.LocFn.Transfer
open MonoidalCategory CartesianMonoidalCategory MonObj
variable {S S' : Scheme.{0}} {G : Over S} {G' : Over S'} [GrpObj G] [GrpObj G'] {f : S' ⟶ S}
  {φ : G'.left ⟶ G.left} {R : Type} [CommRing R]
namespace GlobalTheory.CompanionTheory.Ar.LocFn.Transfer
theorem _root_.solution (h : IsGrpPullback G' G f φ) (y : Sp R ⟶ S') {n : ℕ} (c : Fin n → R)
    (v : Fin n → (epsAt y ⟶ G')) (w : epsAt y ⟶ G') :
    IsComb c (fun i => tanMap h y (v i)) (tanMap h y w) ↔ IsComb c v w := by
  constructor
  · rintro ⟨u, hu, hw⟩
    obtain ⟨u', rfl⟩ : ∃ u' : Fin n → (epsAt y ⟶ G'), u = fun i => tanMap h y (u' i) :=
      ⟨fun i => (tanMap_surjective h y (u i)).choose,
        funext fun i => ((tanMap_surjective h y (u i)).choose_spec).symm⟩
    refine ⟨u', fun i => (eps_left_iff h y _ _ _).1 (hu i), (tanEquiv h y).injective ?_⟩
    have := map_list_prod (tanEquiv h y) (List.ofFn u')
    rw [List.map_ofFn] at this
    rw [this]
    exact hw
  · rintro ⟨u, hu, rfl⟩
    refine ⟨fun i => tanMap h y (u i), fun i => (eps_left_iff h y _ _ _).2 (hu i), ?_⟩
    have := map_list_prod (tanEquiv h y) (List.ofFn u)
    rw [List.map_ofFn] at this
    exact this
end GlobalTheory.CompanionTheory.Ar.LocFn.Transfer
