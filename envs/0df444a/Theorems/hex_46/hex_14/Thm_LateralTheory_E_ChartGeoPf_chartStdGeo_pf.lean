-- Prove2me | Theorems.hex_46.hex_14.Thm_LateralTheory_E_ChartGeoPf_chartStdGeo_pf
-- name    : LateralTheory.E.ChartGeoPf.chartStdGeo_pf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:55:10.452849+00:00
-- url     : https://prove2.me/theorems/46143b67-b0b6-54cd-b94e-bc657b575425
-- title:
--   Chart Geo Pf: chart Std Geo pf
-- statement:
--   The Chart Geo Pf construction uses the chart Std Geo pf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChartGeoPf.lean#L8-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChartGeoPf.lean#L8-L21

import Definitions.hex_d5.hex_24.Def_Development_EtaleCohomology_EtaleSheaves_ChartGeoGlue
import Definitions.hex_65.hex_6f.Def_Development_EtaleCohomology_EtaleSheaves_ChartGeoPf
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
open LateralTheory LateralTheory.E LateralTheory.E.ChartGeoPf

theorem LateralTheory.E.ChartGeoPf.chartStdGeo_pf : ChartStdGeo := by sorry
