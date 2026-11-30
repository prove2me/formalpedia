-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.LF.InvFun.lin_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:01:29.7116+00:00
-- url     : https://prove2.me/submissions/af11076f-f82e-412d-96d5-c2533fa095b9

import Mathlib
import Definitions.hex_6c.hex_6a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_LinearFormDegree_InvFun

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.LF ReciprocityTheory.ChartRestriction.G.LF.InvFun
variable {σ R : Type} [CommRing R]
variable [Fintype σ] [DecidableEq σ]
namespace ReciprocityTheory.ChartRestriction.G.LF.InvFun
theorem _root_.solution (f : σ → MvPowerSeries σ R) : lin 1 f = f := by
  funext i
  simp [lin, Matrix.one_apply]
end ReciprocityTheory.ChartRestriction.G.LF.InvFun
