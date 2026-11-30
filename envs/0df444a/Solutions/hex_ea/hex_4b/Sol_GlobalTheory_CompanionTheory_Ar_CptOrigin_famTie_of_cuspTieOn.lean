-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.CptOrigin.famTie_of_cuspTieOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:58:22.854402+00:00
-- url     : https://prove2.me/submissions/5077f3cb-a274-403f-b638-813b5f5e26e5

import Mathlib
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_96.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FlagIndices
import Definitions.hex_c1.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_CuspFamily
import Definitions.hex_28.hex_ca.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPeriodAtRestrict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
  {II : IntersectionSystem} {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {Ω : Type} [Field Ω]
  [Algebra ℚ Ω] {W : CMType H → Type} [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)]
open GroundTheory.Heights₂.Heights.NineStatements
variable {Y : Model Xo c β} {S₀ : Finset ℕ} {Dc : ComponentData II (CMType H) K J Ω W} {Hd : HodgeData Dc}
  (Or : CptOrigin Y S₀ Dc Hd) {T T' : Set ((Σ k, J k) → ℂ)} {O' Lt : Type} [CommRing O'] [AddCommGroup Lt]
  [Module O' Lt]
variable {Or}
namespace GlobalTheory.CompanionTheory.Ar
namespace CptOrigin
theorem _root_.solution {F : CuspFamily Dc} (e : ∀ a, 𝓞 E ≃+* F.O a)
    (h : ∀ a, Or.CuspTieOn (e a) (F.cusp a))
    (hXo : ∀ (z : Spec (CommRingCat.of ℂ) ⟶ Or.𝔐.X) w, CoordsAt Or.𝔐.ξ Dc.y z w → w ∈ mcPts (mCoordIdeal Dc.y)) :
    Or.FamTie F :=
  ⟨e, fun z w hw hz => h _ z w hw hz ⟨⟨hXo z w hw, fun hb => (Or.bd z w hw).1 hb hz⟩, rfl⟩⟩
end CptOrigin
end GlobalTheory.CompanionTheory.Ar
