-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.SncBase.Patch.ev_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:05:13.127488+00:00
-- url     : https://prove2.me/submissions/1080dd34-7aca-418f-bfdc-841ae93cb5e0

import Mathlib
import Definitions.hex_9b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSncPatchRat
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_34.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncChartOfSmoothCoords
import Definitions.hex_b8.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIsLocalRingIsFractionRingStalk
import Definitions.hex_77.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncPatchAtEachComponent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase GlobalTheory.CompanionTheory.Ar.SncBase.Patch
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.SncBase.Patch
theorem _root_.solution (ξ : Sp Ω ⟶ X) {D D' : X.Opens} (h : D' ≤ D) (hη' : genPt ξ ∈ D') (r : Γ(X, D)) :
    ev ξ D' hη' ((X.presheaf.map (homOfLE h).op).hom r) = ev ξ D (h hη') r := by
  show (Scheme.stalkClosedPointTo ξ).hom (X.presheaf.germ D' (genPt ξ) hη' ((X.presheaf.map (homOfLE h).op).hom r)) =
    (Scheme.stalkClosedPointTo ξ).hom (X.presheaf.germ D (genPt ξ) (h hη') r)
  congr 1
  exact TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE h) _ hη' r
end GlobalTheory.CompanionTheory.Ar.SncBase.Patch
