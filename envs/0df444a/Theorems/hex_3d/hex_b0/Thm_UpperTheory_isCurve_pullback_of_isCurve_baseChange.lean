-- Prove2me | Theorems.hex_3d.hex_b0.Thm_UpperTheory_isCurve_pullback_of_isCurve_baseChange
-- name    : UpperTheory.isCurve_pullback_of_isCurve_baseChange
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:25:24.614328+00:00
-- url     : https://prove2.me/theorems/3db0f57f-717e-559e-a12d-b6563d7ca9fe
-- title:
--   Upper Theory: is Curve pullback of is Curve base Change
-- statement:
--   The Upper Theory construction uses the is Curve pullback of is Curve base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/IsCurvePullbackOfIsCurveBaseChange.lean#L128-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/IsCurvePullbackOfIsCurveBaseChange.lean#L128-L163

import Mathlib
import Definitions.hex_e5.hex_54.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_IsChart
import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
import Definitions.hex_e7.hex_bc.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_IsCurvePullbackOfIsCurveBaseChange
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

theorem UpperTheory.isCurve_pullback_of_isCurve_baseChange :
    ∀ (k L : Type) [Field k] [IsAlgClosed k] [Field L] [Algebra k L] {C : Scheme.{0}} (c : C ⟶ Sp k), IsCurve c → IsCurve (pullback.snd c (Spec.map (CommRingCat.ofHom (algebraMap k L)))) := by sorry
