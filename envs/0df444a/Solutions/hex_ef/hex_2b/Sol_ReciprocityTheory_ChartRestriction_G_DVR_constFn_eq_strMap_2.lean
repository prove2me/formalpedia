-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.DVR.constFn_eq_strMap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:59:01.074727+00:00
-- url     : https://prove2.me/submissions/60738604-245d-4511-8d3f-eb4c8e771886

import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_c5.hex_d2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ThickKer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {V : Type} [CommRing V] {X : Scheme.{0}}
theorem solution (p : X ⟶ Sp V) (U : X.Opens) (a : V) : constFn p U a = strMap p U a := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
