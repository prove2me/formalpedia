-- Prove2me | Theorems.hex_33.hex_38.Thm_GlobalTheory_wickVanish_of_half
-- name    : GlobalTheory.wickVanish_of_half
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-24T23:31:02.689572+00:00
-- url     : https://prove2.me/theorems/33386ae7-89a5-4d3c-a5c3-bbcfce6ced33
-- title:
--   Global Theory: wick Vanish of half
-- statement:
--   The Global Theory construction uses the wick Vanish of half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FormalGroupCharts/WickVanishOfHalf.lean#L14-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FormalGroupCharts/WickVanishOfHalf.lean#L14-L22

import Mathlib
import Definitions.hex_02.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChg
import Definitions.hex_d4.hex_64.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_WickOperatorVanishing
import Definitions.hex_25.hex_f3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GEWick
import Definitions.hex_ff.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_WickVanishOfHalf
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
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB
open GlobalTheory

theorem GlobalTheory.wickVanish_of_half : GE.HalfSt → G2.WickOperatorVanishing := by sorry
