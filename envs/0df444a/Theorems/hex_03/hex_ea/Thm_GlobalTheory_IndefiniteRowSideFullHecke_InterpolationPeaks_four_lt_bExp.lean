-- Prove2me | Theorems.hex_03.hex_ea.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InterpolationPeaks_four_lt_bExp
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.InterpolationPeaks.four_lt_bExp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:24:23.068058+00:00
-- url     : https://prove2.me/theorems/03ea153b-fff8-5840-90eb-619435f8bc75
-- title:
--   Interpolation Peaks: four lt b Exp
-- statement:
--   The Interpolation Peaks construction uses the four lt b Exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/PoincareCuspForms/InterpolationPeaks.lean#L92-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/PoincareCuspForms/InterpolationPeaks.lean#L92-L97

import Mathlib
import Definitions.hex_b0.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_BasePsiLeviLowerBound
import Definitions.hex_de.hex_ee.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_InterpolationPeaks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.InterpolationPeaks
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates
open MeasureTheory Topology
open scoped ContDiff ENNReal
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable (E)
variable {E}

theorem GlobalTheory.IndefiniteRowSideFullHecke.InterpolationPeaks.four_lt_bExp (X : Data E r) (hf : 0 < X.Ψ.card) (hr : 0 < r) :
    4 * (X.Ψ.card : ℝ) * (r : ℝ) ^ 2 < bExp X := by sorry
