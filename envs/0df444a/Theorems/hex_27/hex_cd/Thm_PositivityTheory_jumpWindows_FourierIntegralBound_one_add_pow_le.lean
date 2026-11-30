-- Prove2me | Theorems.hex_27.hex_cd.Thm_PositivityTheory_jumpWindows_FourierIntegralBound_one_add_pow_le
-- name    : PositivityTheory.jumpWindows.FourierIntegralBound.one_add_pow_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:26:38.097121+00:00
-- url     : https://prove2.me/theorems/27cdd4bf-a8b6-52c4-9905-daa2a99bebbd
-- title:
--   Fourier Integral Bound: one add pow le
-- statement:
--   The Fourier Integral Bound construction uses the one add pow le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/FourierIntegralBound.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/FourierIntegralBound.lean#L15-L16

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_3e.hex_7c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FirstStatementC
import Definitions.hex_c4.hex_42.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_FourierIntegralBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GlobalTheory.CuspGeneric Topology
open scoped ContDiff
open PositivityTheory PositivityTheory.jumpWindows
open PositivityTheory.jumpWindows.FourierIntegralBound
open Real

theorem PositivityTheory.jumpWindows.FourierIntegralBound.one_add_pow_le (t : ℝ) (ht : 0 ≤ t) (N : ℕ) : (1 + t) ^ N ≤ 2 ^ N * (1 + t ^ N) := by sorry
