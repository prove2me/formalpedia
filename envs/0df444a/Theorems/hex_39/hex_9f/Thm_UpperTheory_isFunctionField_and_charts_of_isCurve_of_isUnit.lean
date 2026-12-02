-- Prove2me | Theorems.hex_39.hex_9f.Thm_UpperTheory_isFunctionField_and_charts_of_isCurve_of_isUnit
-- name    : UpperTheory.isFunctionField_and_charts_of_isCurve_of_isUnit
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T18:14:50.193357+00:00
-- url     : https://prove2.me/theorems/399f0f6b-b08a-57f9-bd4c-dda72d462ff6
-- title:
--   Upper Theory: is Function Field and charts of is Curve of is Unit
-- statement:
--   The Upper Theory construction uses the is Function Field and charts of is Curve of is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/IsFunctionFieldAndChartsOfIsCurveOfIsUnit.lean#L21-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/IsFunctionFieldAndChartsOfIsCurveOfIsUnit.lean#L21-L61

import Mathlib
import Definitions.hex_e5.hex_54.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_IsChart
import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
import Definitions.hex_35.hex_34.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_IsFunctionFieldAndChartCoverOfIsCurve
import Definitions.hex_55.hex_48.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_BaseChangeCurveFunctionFieldCompOfNormal
import Definitions.hex_b0.hex_bd.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_IsFunctionFieldAndChartsOfIsCurveOfIsUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC GroundTheory.FunctionField UpperTheory.Et.Sel LateralTheory.E.E4
open scoped TensorProduct

theorem UpperTheory.isFunctionField_and_charts_of_isCurve_of_isUnit :
    Hyps → ∀ (q : ℕ) [NeZero q], ∀ (k : Type) [Field k] [IsAlgClosed k], IsUnit (q : k) → ∀ {C : Scheme.{0}} [IsIntegral C] (c : C ⟶ Sp k), IsCurve c → ∀ [Algebra k C.functionField], Spec.map (CommRingCat.ofHom (algebraMap k C.functionField)) = (C.fromSpecStalk (genericPoint C)) ≫ c → IsFunctionField k C.functionField ∧ Charts k C.functionField q := by sorry
