-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.exists_ne_genericPoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:37:01.447092+00:00
-- url     : https://prove2.me/submissions/370b5482-a565-4cb8-afd0-67975c479430

import Mathlib
import Definitions.hex_20.hex_ae.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveBase
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_e4.hex_9d.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveFunctionField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open CategoryTheory AlgebraicGeometry Order Topology
universe u
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
variable {k : Type u} [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))] [IsIntegral X]
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (hX : topologicalKrullDim X = 1) : ∃ x : X, x ≠ genericPoint X := by
  by_contra! h
  have : Subsingleton X := ⟨fun a b => (h a).trans (h b).symm⟩
  let := specializationOrder X
  have h0 : topologicalKrullDim X ≤ 0 := by
    unfold topologicalKrullDim
    rw [Order.krullDim_eq_of_orderIso irreducibleSetEquivPoints]
    exact Order.krullDim_nonpos_of_subsingleton
  rw [hX] at h0
  exact absurd h0 (by decide)
end GroundTheory.Arith.SchemeCoh
