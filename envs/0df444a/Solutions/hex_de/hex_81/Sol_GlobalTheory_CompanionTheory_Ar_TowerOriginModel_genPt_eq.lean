-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TowerOriginModel.genPt_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:58:17.312132+00:00
-- url     : https://prove2.me/submissions/60fcc9d8-77e7-44ec-843f-272e432349b2

import Mathlib
import Definitions.hex_db.hex_23.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TowerOrigin
import Definitions.hex_21.hex_f6.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BadExists
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TowerOriginModel
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Tor.Level H}
  {Xo : Moduli D l} {c : Coeff l}
variable {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)} {T : Top.RootTower (CMType H) (D.p + D.q)}
variable {O : Type} [CommRing O] {β : O →+* c.F} {Y' : Model Xo c β} {S : Finset ℕ}
  {RM : Top.RootModel (CMType H) (D.p + D.q)}
  {Sys : PB.AnSys (Top.dimFl (CMType H) (D.p + D.q)) (Option (RootIx D))} {Fx : FixedData Y' Sys}
namespace GlobalTheory.CompanionTheory.Ar.TowerOriginModel
theorem _root_.solution (o : RootOrigin Y' S RM Fx) : genPt Fx.ξf = genPt o.𝔐.ξ₀ := by
  have hsub : ∀ (K : Type) [Field K] (p q : PrimeSpectrum K), p = q := fun K _ p q =>
    PrimeSpectrum.ext ((Ideal.eq_bot_of_prime p.asIdeal).trans (Ideal.eq_bot_of_prime q.asIdeal).symm)
  have h1 := o.g_over
  have h2 := o.𝔐.fn_over
  unfold Dominates at h2
  rw [h1] at h2
  have h3 : Fx.ξf ((spMap o.g) (IsLocalRing.closedPoint RM.Ω)) =
      o.𝔐.ξ₀ ((Spec.map (CommRingCat.ofHom o.𝔐.fn)) (IsLocalRing.closedPoint RM.Ω)) :=
    congrArg (fun φ => φ (IsLocalRing.closedPoint RM.Ω)) h2
  unfold genPt
  rw [hsub Fx.Ωf (IsLocalRing.closedPoint Fx.Ωf) ((spMap o.g) (IsLocalRing.closedPoint RM.Ω)),
    hsub o.𝔐.Ω₀ (IsLocalRing.closedPoint o.𝔐.Ω₀)
      ((Spec.map (CommRingCat.ofHom o.𝔐.fn)) (IsLocalRing.closedPoint RM.Ω))]
  exact h3
end GlobalTheory.CompanionTheory.Ar.TowerOriginModel
