-- Prove2me | Theorems.hex_1a.hex_38.Thm_GlobalTheory_UChart_denseRange_jK
-- name    : GlobalTheory.UChart.denseRange_jK
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T00:04:48.210793+00:00
-- url     : https://prove2.me/theorems/1a380903-f2b9-50b4-85f4-678ae02421c2
-- title:
--   UChart: dense Range j K
-- statement:
--   The UChart construction uses the dense Range j K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartRingActionCompatibleExtended.lean#L15-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartRingActionCompatibleExtended.lean#L15-L23

import Mathlib
import Definitions.hex_dc.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FromBaseAlt
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_a8.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartRingActionCompatibleExtended
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.UChart

theorem GlobalTheory.UChart.denseRange_jK (R : Type) [CommRing R] [IsDomain R] : DenseRange (jK R) := by sorry
