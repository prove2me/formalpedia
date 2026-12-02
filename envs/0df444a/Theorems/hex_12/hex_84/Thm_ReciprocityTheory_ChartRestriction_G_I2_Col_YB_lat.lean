-- Prove2me | Theorems.hex_12.hex_84.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_YB_lat
-- name    : ReciprocityTheory.ChartRestriction.G.I2.Col.YB_lat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T10:37:40.618247+00:00
-- url     : https://prove2.me/theorems/128426f1-f487-5522-824c-f9a42f22defc
-- title:
--   Col: YB lat
-- statement:
--   The Col construction uses the YB lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/QuotientTorusMinimumBound.lean#L263-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/QuotientTorusMinimumBound.lean#L263-L265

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
variable {X : PT E} {I : Submodule ℤ (Vsp X.dim)} {DF : ℕ} {P : Par X DF} (hI : IsSplit P I)
include hI
variable (hP : Ext.PackingCount)

theorem ReciprocityTheory.ChartRestriction.G.I2.Col.YB_lat (q : ℕ) {t : EuclideanSpace ℂ (Fin (gB (IR I)))} : t ∈ lat (YB hI hP q).b ↔ t ∈ GB X I := by sorry
