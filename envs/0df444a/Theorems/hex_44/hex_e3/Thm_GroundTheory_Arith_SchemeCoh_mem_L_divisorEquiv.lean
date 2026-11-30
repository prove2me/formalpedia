-- Prove2me | Theorems.hex_44.hex_e3.Thm_GroundTheory_Arith_SchemeCoh_mem_L_divisorEquiv
-- name    : GroundTheory.Arith.SchemeCoh.mem_L_divisorEquiv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:28:58.95771+00:00
-- url     : https://prove2.me/theorems/44e3ab02-bee1-408a-b517-553b33ad81c0
-- title:
--   Scheme Coh: mem L divisor Equiv
-- statement:
--   The Scheme Coh construction uses the mem L divisor Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/CurveDivisors.lean#L61-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/CurveDivisors.lean#L61-L73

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
variable [IsFunctionField k X.functionField]

theorem GroundTheory.Arith.SchemeCoh.mem_L_divisorEquiv (hX : topologicalKrullDim X ≤ 1) (D : WeilDivisor X)
    (f : X.functionField) :
    f ∈ Divisor.L (divisorEquiv (k := k) hX D) ↔
      ∀ Z : PrimeDivisor X, Z.valuation f ≤ WithZero.exp (D Z) := by sorry
