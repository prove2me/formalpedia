-- Prove2me | Theorems.hex_0e.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_cont_wc
-- name    : ReciprocityTheory.ChartRestriction.G.I2.Col.cont_wc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T12:06:28.480247+00:00
-- url     : https://prove2.me/theorems/0ea5c6d1-015e-568c-8a59-c91c4a084266
-- title:
--   Col: cont wc
-- statement:
--   The Col construction uses the cont wc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/ContinuousPointNormSqQuotient.lean#L87-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/ContinuousPointNormSqQuotient.lean#L87-L89

import Definitions.hex_63.hex_71.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ThresholdGeDimension
import Definitions.hex_d4.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ContinuousPointNormSqQuotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open Complex NumberField MeasureTheory
open scoped InnerProductSpace ENNReal Pointwise
noncomputable section
open ReciprocityTheory.ChartRestriction.G.I2.Col
variable {E : Type} [Field E] [NumberField E]
variable {X : PT E} {I : Submodule ℤ (Vsp X.dim)} {DF : ℕ} {P : Par X DF} (hI : IsSplit P I)
  (hP : Ext.PackingCount) (β : EuclideanSpace ℂ (Fin (gB (IR I))) → ℂ)
variable {β} (hβ : β ∈ (YB hI hP P.q).Sec P.q)
include hβ
omit hβ

theorem ReciprocityTheory.ChartRestriction.G.I2.Col.cont_wc (c : Qc X I) : Continuous (wc X I P.q c) := by sorry
