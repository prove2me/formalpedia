-- Prove2me | solution 2 for GlobalTheory.nonzeroLocus_secCast
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:39:40.280399+00:00
-- url     : https://prove2.me/submissions/583e078f-2688-4696-9cce-c342d863fcc6

import Mathlib
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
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
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open LBGerm
variable {X Y Y' Z : Scheme.{0}}
variable {L : LB X} {l m n : ℕ}
theorem solution (h : m = n) (s : (lbPow L m).Sec) : nonzeroLocus (secCast h s) = nonzeroLocus s := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
