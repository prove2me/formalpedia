-- Prove2me | solution 2 for GlobalTheory.AnArc.norm_eq_coord
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:53.00876+00:00
-- url     : https://prove2.me/submissions/765be4c4-c799-4e45-b269-6c7b1e33b804

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_7c.hex_17.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_DegeneratingToriPeriodMapEqBaseOfYEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (hermForm eTwoPi)
attribute [instance] AnArc.acg AnArc.free AnArc.fin AnArc.mod AnArc.discrete
open GlobalTheory.AnArc
variable {O : Type} [CommRing O] [StarRing O] (A : AnArc O)
theorem solution (l : A.X →+ ℂ) : ‖l‖ = ‖A.coord l‖ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
