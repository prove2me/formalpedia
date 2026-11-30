-- Prove2me | Theorems.hex_26.hex_d5.Thm_PositivityTheory_Xgp_fib_stereo_hasDerivAt_ht
-- name    : PositivityTheory.Xgp.fib_stereo.hasDerivAt_ht
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:55:46.407018+00:00
-- url     : https://prove2.me/theorems/26d5e9d6-de79-463f-9689-fcf0ac35cb98
-- title:
--   fib stereo: has Deriv At ht
-- statement:
--   The fib stereo construction uses the has Deriv At ht property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/LintegralStereo.lean#L76-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/LintegralStereo.lean#L76-L86

import Mathlib
import Definitions.hex_03.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PSphereLongitudeCoordinates
import Definitions.hex_ba.hex_e0.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_LintegralStereo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.fib_stereo
open MeasureTheory Set GroundTheory.Heights₂.Heights.FlagBundles
open scoped ENNReal NNReal
noncomputable section

theorem PositivityTheory.Xgp.fib_stereo.hasDerivAt_ht (ρ : ℝ) : HasDerivAt ht (-(4 * ρ) / (1 + ρ ^ 2) ^ 2) ρ := by sorry
