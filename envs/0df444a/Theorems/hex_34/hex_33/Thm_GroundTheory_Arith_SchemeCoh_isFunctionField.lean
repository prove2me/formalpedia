-- Prove2me | Theorems.hex_34.hex_33.Thm_GroundTheory_Arith_SchemeCoh_isFunctionField
-- name    : GroundTheory.Arith.SchemeCoh.isFunctionField
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:47:19.95036+00:00
-- url     : https://prove2.me/theorems/34334b7d-b647-418d-8dcc-eef0953b0920
-- title:
--   Scheme Coh: is Function Field
-- statement:
--   The Scheme Coh construction uses the is Function Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/CurveFunctionField.lean#L110-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/CurveFunctionField.lean#L110-L163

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

theorem GroundTheory.Arith.SchemeCoh.isFunctionField [LocallyOfFiniteType (X ↘ Spec (.of k))]
    (hX : topologicalKrullDim X = 1) :
    GroundTheory.FunctionField.IsFunctionField k X.functionField := by sorry
