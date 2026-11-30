-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.Ex.pow_b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:57:02.192419+00:00
-- url     : https://prove2.me/submissions/8b61b843-d442-4ca0-9d9f-54713b74b898

import Definitions.hex_8f.hex_98.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_MoveQkCore
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_f5.hex_2a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsGenVal
import Theorems.hex_ca.hex_93.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Ex_mul_b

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
theorem _root_.solution (p : Ex h c) (n : ℕ) : (p ^ n).b = p.b ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ n ih => rw [pow_succ, pow_succ, Ex.mul_b, ih]
end Ex
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
