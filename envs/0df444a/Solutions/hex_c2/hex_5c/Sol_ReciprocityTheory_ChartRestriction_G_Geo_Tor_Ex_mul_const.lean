-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.Ex.mul_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:43:38.043822+00:00
-- url     : https://prove2.me/submissions/2bc5b547-fd5f-411d-be84-d8cee7bc95ee

import Definitions.hex_8f.hex_98.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_MoveQkCore
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_f5.hex_2a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsGenVal
import Theorems.hex_d0.hex_5f.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_face__944b82dcaa95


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {A U : Type} [CommGroup A] [CommGroup U] {θ : A → A → A → U}
variable {h : IsCub θ} {c : A}
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace Ex
theorem _root_.solution (p : Ex h c) (x : U) : p * ⟨1, x⟩ = ⟨p.b, p.u * x⟩ :=
  Ex.ext (by show p.b * 1 = p.b; exact _root_.mul_one _)
    (by show p.u * x * (θ c p.b 1)⁻¹ = p.u * x; rw [h.face₃, inv_one, _root_.mul_one])
end Ex
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
