-- Prove2me | Theorems.hex_24.hex_31.Thm_Formalism_MainNotions_S_Gauge_expSet_ball_eq_image
-- name    : Formalism.MainNotions.S.Gauge.expSet_ball_eq_image
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:56:51.582632+00:00
-- url     : https://prove2.me/theorems/2431d030-a064-53a8-8752-378aaadfa67e
-- title:
--   Gauge: exp Set ball eq image
-- statement:
--   The Gauge construction uses the exp Set ball eq image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SGaugeDensG.lean#L123-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SGaugeDensG.lean#L123-L131

import Definitions.hex_1e.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensB
import Definitions.hex_90.hex_e5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Set Function
open scoped ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
variable {n : ℕ}
variable {ε : Fin n → Bool}

theorem Formalism.MainNotions.S.Gauge.expSet_ball_eq_image (ε : Fin n → Bool) (ρ : ℝ) :
    expSet ε (Metric.ball (0 : gLie ε) ρ) = expC ε '' Metric.ball 0 ρ := by sorry
