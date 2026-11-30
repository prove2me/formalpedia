-- Prove2me | Theorems.hex_43.hex_63.Thm_GlobalTheory_gs_chartSec
-- name    : GlobalTheory.gs_chartSec
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:25:20.177348+00:00
-- url     : https://prove2.me/theorems/4363e976-de8e-537c-8ecb-46384c3a02d5
-- title:
--   Global Theory: gs chart Sec
-- statement:
--   The Global Theory construction uses the gs chart Sec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/MemNonzeroLocusIffPowFn.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/MemNonzeroLocusIffPowFn.lean#L27-L30

import Mathlib
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open LBGerm
variable {X Y Y' Z : Scheme.{0}}
variable {A' : LB Y'} {A : LB Y} {h : Y' ⟶ Y}

theorem GlobalTheory.gs_chartSec (a : ChartPull A' A h) (s : A.Sec) (r : Z ⟶ Y') (z : Z) (i : A'.ι) (hz : r z ∈ A'.U i) :
    gs r z _ ((chartSec a s).f i) = gs (r ≫ h) z _ (s.f (a.idx i)) := by sorry
