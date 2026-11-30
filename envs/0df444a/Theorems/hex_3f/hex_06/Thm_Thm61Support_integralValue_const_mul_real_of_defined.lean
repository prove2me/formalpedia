-- Prove2me | Theorems.hex_3f.hex_06.Thm_Thm61Support_integralValue_const_mul_real_of_defined
-- name    : Thm61Support.integralValue_const_mul_real_of_defined
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-12T20:26:41.989854+00:00
-- url     : https://prove2.me/theorems/3f06d18c-9587-453b-9349-2f77fc389d12
-- title:
--   Chapter 6, thm_6_1: Thm61Support.integralValue_const_mul_real_of_defined
-- statement:
--   Source theorem `Thm61Support.integralValue_const_mul_real_of_defined` from Chapter 6, module `thm_6_1`. Its exact formal statement is shown below and awaits a mathematical read-back.
-- source:
--   https://github.com/wkshum/ProbabilityTheory/blob/e6387d4fd8005d627d2aec40d10f039ddb4e4b40/ProbabilityTheory/chapter_06/thm_6_1.lean

import Definitions.hex_03.hex_10.Def_ProbabilityTheory_chapter_06_def_6_2_F000
import Mathlib.MeasureTheory.Function.SimpleFunc
import Mathlib.Tactic

open MeasureTheory
open scoped BigOperators

variable {Ω : Type*} [MeasurableSpace Ω]

namespace Thm61Support

theorem integralValue_const_mul_real_of_defined (μ : Measure Ω) (X : SimpleFunc Ω EReal)
    (α : ℝ) (hXdef : simpleFunctionIntegralDefined μ X) :
    simpleFunctionIntegralValue μ (X.map fun x => (α : EReal) * x) =
      (α : EReal) * simpleFunctionIntegralValue μ X := by sorry

end Thm61Support
