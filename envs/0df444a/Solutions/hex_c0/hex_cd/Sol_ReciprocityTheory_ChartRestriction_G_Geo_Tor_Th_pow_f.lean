-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.Th.pow_f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T08:51:56.103049+00:00
-- url     : https://prove2.me/submissions/423c8ec3-7c7b-4a9e-bc23-fe9f4d5cd2a4

import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_84.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThMonoidFirstComponent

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {A U : Type} [CommGroup A] [CommGroup U]
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace Th
theorem _root_.solution (g : Th A U) (n : ℕ) (y : A) : (g ^ n).f y = ∏ j ∈ Finset.range n, g.f (y * g.x ^ j) := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih => rw [pow_succ, Th.mul_f, ih, Th.theta_pow_x, Finset.prod_range_succ]
end Th
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
