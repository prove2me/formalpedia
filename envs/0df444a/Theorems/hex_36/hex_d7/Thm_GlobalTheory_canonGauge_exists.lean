-- Prove2me | Theorems.hex_36.hex_d7.Thm_GlobalTheory_canonGauge_exists
-- name    : GlobalTheory.canonGauge_exists
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:05:11.609151+00:00
-- url     : https://prove2.me/theorems/36d7c9db-63fe-5df3-9505-9c86b74385fa
-- title:
--   Global Theory: canon Gauge exists
-- statement:
--   The Global Theory construction uses the canon Gauge exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FormalGroupCharts/CanonGaugeExists.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FormalGroupCharts/CanonGaugeExists.lean#L11-L12

import Mathlib
import Definitions.hex_02.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChg
import Definitions.hex_d4.hex_64.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_WickOperatorVanishing
import Definitions.hex_25.hex_f3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GEWick
import Definitions.hex_92.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_CanonGaugeOfLog
import Definitions.hex_fe.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_PderivSecondEvFirstPointEqZero
import Definitions.hex_dc.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_CanonGaugeExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB
open GlobalTheory

theorem GlobalTheory.canonGauge_exists : CanonGaugeSt := by sorry
