-- Prove2me | Theorems.hex_20.hex_58.Thm_GlobalTheory_T_isClassFunction_bernsteinZelevinskyDerivative
-- name    : GlobalTheory.T.isClassFunction_bernsteinZelevinskyDerivative
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T23:18:57.160151+00:00
-- url     : https://prove2.me/theorems/20581ebb-2120-5941-878a-68f9ea9c650a
-- title:
--   T: is Class Function bernstein Zelevinsky Derivative
-- statement:
--   The T construction uses the is Class Function bernstein Zelevinsky Derivative property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsClassFunctionBernsteinZelevinskyDerivativeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsClassFunctionBernsteinZelevinskyDerivativeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_9a.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsClassFunctionBernsteinZelevinskyDerivative
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_cb.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsClassFunctionBernsteinZelevinskyDerivativeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isClassFunction_bernsteinZelevinskyDerivative : ∀ (g : ℕ) [Fact g.Prime] (ψ : AddChar (ZMod g) ℂ) (i n : ℕ) (F : Gn g n → ℂ), i < n → IsMirClass F → IsClass (der ψ i F) := by sorry
