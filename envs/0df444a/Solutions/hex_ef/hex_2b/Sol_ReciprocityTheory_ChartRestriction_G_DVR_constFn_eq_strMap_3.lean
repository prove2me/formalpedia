-- Prove2me | solution 3 for ReciprocityTheory.ChartRestriction.G.DVR.constFn_eq_strMap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:42:19.291555+00:00
-- url     : https://prove2.me/submissions/2f7267f8-1d68-4580-b2d3-fe8551e9d892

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold constFn; try unfold strMap; first | rfl | ring | abel | norm_num | simp_all | grind)
