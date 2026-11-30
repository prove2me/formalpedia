-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.divisorEquiv_apply_toPlace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T23:35:21.006402+00:00
-- url     : https://prove2.me/submissions/e3d1cf67-2419-4d59-b55d-36d1d2e22779

import Mathlib
import Definitions.hex_f5.hex_f3.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurvePlaces
import Definitions.hex_54.hex_2e.Def_GroundTheory_FunctionField_Divisor
import Definitions.hex_9d.hex_c3.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveDivisors

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open CategoryTheory AlgebraicGeometry Order Topology Module
open scoped WithZero
universe u
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open GroundTheory.FunctionField
variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X]
  [IsLocallyNoetherian X] [IsNormalScheme X]
variable [IsProper (X ↘ Spec (.of k))]
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (hX : topologicalKrullDim X ≤ 1) (D : WeilDivisor X)
    (Z : PrimeDivisor X) : divisorEquiv (k := k) hX D Z.toPlace = D Z := by
  change Finsupp.equivMapDomain (placeEquiv hX) D (placeEquiv (k := k) hX Z) = D Z
  rw [Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply]
end GroundTheory.Arith.SchemeCoh
