-- Prove2me | Theorems.hex_0d.hex_53.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_uQ_dist
-- name    : ReciprocityTheory.ChartRestriction.G.I2.Col.uQ_dist
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T11:28:54.356304+00:00
-- url     : https://prove2.me/theorems/0d5392b2-2676-53c9-9e90-88b145f4e8bd
-- title:
--   Col: u Q dist
-- statement:
--   The Col construction uses the u Q dist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/UQEqZero.lean#L56-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/UQEqZero.lean#L56-L60

import Definitions.hex_71.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TranslationZeroModeLift
import Definitions.hex_8d.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_UQEqZero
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
variable {X : PT E} {I : Submodule ℤ (Vsp X.dim)}
variable {DF : ℕ} {P : Par X DF} (hI : IsSplit P I)
include hI

theorem ReciprocityTheory.ChartRestriction.G.I2.Col.uQ_dist {c c' : Qc X I} (h : c ≠ c') :
    Real.sqrt (b0 (E := E) P.q P.R0) ≤ dist (uQ X I c) (uQ X I c') := by sorry
