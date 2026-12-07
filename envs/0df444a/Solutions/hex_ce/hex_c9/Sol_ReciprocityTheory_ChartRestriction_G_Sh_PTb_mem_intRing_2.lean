-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.Sh.PTb.mem_intRing
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:58:16.222756+00:00
-- url     : https://prove2.me/submissions/18f61773-8e25-4939-9f0e-67e3e68e66b2

import Mathlib
import Definitions.hex_05.hex_da.Def_ReciprocityTheory_DualLattices_VEqZeroOfPowEqOne
import Definitions.hex_51.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_TangentEqLcZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Sh ReciprocityTheory.ChartRestriction.G.Sh.PTb
open MvPowerSeries ReciprocityTheory.PGsh
noncomputable section
variable {C : Type} [Field C]
theorem solution {v : AddValuation C (WithTop ℝ)} {x : C} :
    x ∈ intRing v ↔ IsIntV v x := by 
  exact Iff.rfl
