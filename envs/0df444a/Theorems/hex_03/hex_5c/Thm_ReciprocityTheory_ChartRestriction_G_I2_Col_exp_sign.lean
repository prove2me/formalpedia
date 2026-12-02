-- Prove2me | Theorems.hex_03.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_exp_sign
-- name    : ReciprocityTheory.ChartRestriction.G.I2.Col.exp_sign
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T10:37:38.460891+00:00
-- url     : https://prove2.me/theorems/035c0fc0-6a81-518a-9bdf-6146576df0d4
-- title:
--   Col: exp sign
-- statement:
--   The Col construction uses the exp sign property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/QuotientTorusMinimumBound.lean#L203-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/QuotientTorusMinimumBound.lean#L203-L211

import Definitions.hex_d9.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_MemOfProjTwoEqZero
import Definitions.hex_3e.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PropASt
import Definitions.hex_8a.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_QuotientTorusMinimumBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open Complex NumberField
open scoped InnerProductSpace
noncomputable section
open ReciprocityTheory.ChartRestriction.G.I2.Col
variable {E : Type} [Field E] [NumberField E]

theorem ReciprocityTheory.ChartRestriction.G.I2.Col.exp_sign (q : ℕ) (k : ℤ) :
    cexp (-(Real.pi * q * (k : ℝ)) * I) = (((-1 : ℝ) ^ k : ℝ) : ℂ) ^ q := by sorry
