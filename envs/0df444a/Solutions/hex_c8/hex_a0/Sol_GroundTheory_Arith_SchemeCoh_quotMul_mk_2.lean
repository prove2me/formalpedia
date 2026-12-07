-- Prove2me | solution 2 for GroundTheory.Arith.SchemeCoh.quotMul_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:36:11.469051+00:00
-- url     : https://prove2.me/submissions/25818d5b-94f7-4164-a9fe-d66bfe562051

import Mathlib
import Definitions.hex_a5.hex_8a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveCohomologySheaves
import Definitions.hex_ef.hex_8e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_CechFunctor
import Definitions.hex_63.hex_d3.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveCohomology
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits Topology
universe w' u
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
variable [IsIntegral X]
variable [IsNoetherian X] [IsNormalScheme X] (D : WeilDivisor X)
theorem solution (c : k) (x : X) (f : X.functionField) :
    quotMul D c x (QuotientAddGroup.mk f) = QuotientAddGroup.mk (algebraMap k X.functionField c * f) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
