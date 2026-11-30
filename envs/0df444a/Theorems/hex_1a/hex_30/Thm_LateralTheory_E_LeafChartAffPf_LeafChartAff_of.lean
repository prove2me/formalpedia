-- Prove2me | Theorems.hex_1a.hex_30.Thm_LateralTheory_E_LeafChartAffPf_LeafChartAff_of
-- name    : LateralTheory.E.LeafChartAffPf.LeafChartAff_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:31:32.464061+00:00
-- url     : https://prove2.me/theorems/1a3097e5-cd85-5161-81ef-5396b933486e
-- title:
--   Leaf Chart Aff Pf: Leaf Chart Aff of
-- statement:
--   The Leaf Chart Aff Pf construction uses the Leaf Chart Aff of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafChartAffPf.lean#L31-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafChartAffPf.lean#L31-L38

import Definitions.hex_5e.hex_f1.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartPf
import Definitions.hex_9e.hex_7d.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartAffPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.E LateralTheory.E.LeafChartAffPf

theorem LateralTheory.E.LeafChartAffPf.LeafChartAff_of (hG : ChartGeo) (hW : ChartAway) : LateralTheory.E.LeafChartPf.LeafChartAff := by sorry
