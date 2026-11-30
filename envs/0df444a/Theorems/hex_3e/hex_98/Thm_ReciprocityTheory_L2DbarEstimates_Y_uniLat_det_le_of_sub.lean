-- Prove2me | Theorems.hex_3e.hex_98.Thm_ReciprocityTheory_L2DbarEstimates_Y_uniLat_det_le_of_sub
-- name    : ReciprocityTheory.L2DbarEstimates.Y.uniLat_det_le_of_sub
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:05:14.859801+00:00
-- url     : https://prove2.me/theorems/3e98c109-ac22-4e31-9aa4-6deb2a6e401c
-- title:
--   Y: uni Lat det le of sub
-- statement:
--   The Y construction uses the uni Lat det le of sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/PlurisubharmonicCharts/UniLatA.lean#L25-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/PlurisubharmonicCharts/UniLatA.lean#L25-L73

import Mathlib
import Definitions.hex_87.hex_0a.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_UniLatA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y
open Matrix
open scoped MatrixOrder

theorem ReciprocityTheory.L2DbarEstimates.Y.uniLat_det_le_of_sub {ι : Type*} [Fintype ι] [DecidableEq ι] {G H : Matrix ι ι ℝ}
    (hG : G.PosDef) (hGH : (H - G).PosSemidef) : G.det ≤ H.det := by sorry
