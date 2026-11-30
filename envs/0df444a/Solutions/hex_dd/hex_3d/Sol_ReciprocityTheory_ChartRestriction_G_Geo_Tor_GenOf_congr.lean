-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.GenOf.congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T09:04:07.453194+00:00
-- url     : https://prove2.me/submissions/b5c09b0b-e5b9-4ca6-aa2d-718a3aaea445

import Definitions.hex_d9.hex_fa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_MixCore
import Definitions.hex_a8.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubicalLawRight
import Definitions.hex_44.hex_98.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsPullSnd
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {X Y Y' : Scheme.{0}} (M : LB X)
variable {M} {F F' : ∀ (U : Type) [CommGroup U], ((Y ⟶ X) → U) → U}
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GenOf
theorem _root_.solution (a : GenOf M F) (e : ∀ (U : Type) [CommGroup U] h, F U h = F' U h) : GenOf M F' := by
  obtain ⟨K, _, φ, ε, u, hu, hF⟩ := a
  exact ⟨K, inferInstance, φ, ε, u, hu, fun U _ h => (hF U h).trans (e U h)⟩
end GenOf
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
