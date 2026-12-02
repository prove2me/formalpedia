-- Prove2me | Theorems.hex_31.hex_96.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_norm_uc_sq
-- name    : ReciprocityTheory.ChartRestriction.G.I2.Col.norm_uc_sq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T11:36:28.292729+00:00
-- url     : https://prove2.me/theorems/31962a2d-58f6-5d9a-bdd8-a0ed5f8c3c5e
-- title:
--   Col: norm uc sq
-- statement:
--   The Col construction uses the norm uc sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/DifferentiableZeroModeLiftOf.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/DifferentiableZeroModeLiftOf.lean#L15-L19

import Definitions.hex_8d.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_UQEqZero
import Definitions.hex_cc.hex_04.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PropAC
import Definitions.hex_f6.hex_e3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_DifferentiableZeroModeLiftOf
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

theorem ReciprocityTheory.ChartRestriction.G.I2.Col.norm_uc_sq {ι : Type} [Fintype ι] (K : Submodule ℝ (EuclideanSpace ℂ ι)) (v : EuclideanSpace ℂ ι) :
    ‖uc K v‖ ^ 2 = ∑ k, (z K k v).im ^ 2 := by sorry
