-- Prove2me | Theorems.hex_14.hex_18.Thm_GlobalTheory_ArithHeightModel_hasFDerivAt_u
-- name    : GlobalTheory.ArithHeightModel.hasFDerivAt_u
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T08:30:29.957526+00:00
-- url     : https://prove2.me/theorems/14188503-2a6c-5019-be4a-cdde9fa77dc0
-- title:
--   Arith Height Model: has FDeriv At u
-- statement:
--   The Arith Height Model construction uses the has FDeriv At u property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/MemSmallSecTrivShift.lean#L101-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/MemSmallSecTrivShift.lean#L101-L107

import Mathlib
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Definitions.hex_aa.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VolumeBallOne
import Definitions.hex_95.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemSmallSecTrivShift
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open ReciprocityTheory.L2DbarEstimates (V cHess leviV wd wdb bas)
open GlobalTheory.Points GlobalTheory.ChartGlue GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier
open scoped ContDiff ENNReal
open GlobalTheory GlobalTheory.ArithHeightModel
variable {k : Type} [CommRing k] {σ : k →+* ℂ} {D : ℕ}

theorem GlobalTheory.ArithHeightModel.hasFDerivAt_u (v : V 1) : HasFDerivAt u
    ((2 * (v 0).re) • Complex.reCLM.comp crd + (2 * (v 0).im) • Complex.imCLM.comp crd) v := by sorry
