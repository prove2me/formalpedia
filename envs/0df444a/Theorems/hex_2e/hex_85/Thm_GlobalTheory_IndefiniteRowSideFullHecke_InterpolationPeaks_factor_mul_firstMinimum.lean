-- Prove2me | Theorems.hex_2e.hex_85.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InterpolationPeaks_factor_mul_firstMinimum
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.InterpolationPeaks.factor_mul_firstMinimum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:12:58.603379+00:00
-- url     : https://prove2.me/theorems/2e8525c6-f433-4e07-83f8-7080a5eed7bc
-- title:
--   Interpolation Peaks: factor mul first Minimum
-- statement:
--   The Interpolation Peaks construction uses the factor mul first Minimum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/PoincareCuspForms/InterpolationPeaks.lean#L99-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/PoincareCuspForms/InterpolationPeaks.lean#L99-L101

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

theorem GlobalTheory.IndefiniteRowSideFullHecke.InterpolationPeaks.factor_mul_firstMinimum {X : Data E r} (Xa : ArchInM X) : tFac Xa * Xa.a1 = Xa.c1 + Xa.a1 := by sorry
