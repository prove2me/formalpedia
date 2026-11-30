-- Prove2me | Theorems.hex_3a.hex_fc.Thm_Formalism_MainNotions_S_Gauge_expC_injOn
-- name    : Formalism.MainNotions.S.Gauge.expC_injOn
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:37:32.355138+00:00
-- url     : https://prove2.me/theorems/3afca7bb-347c-5b16-b1a9-1468141e95ac
-- title:
--   Gauge: exp C inj On
-- statement:
--   The Gauge construction uses the exp C inj On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SGaugeDensV.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SGaugeDensV.lean#L15-L20

import Definitions.hex_1e.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensB
import Definitions.hex_e2.hex_94.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
variable {n : ℕ}

theorem Formalism.MainNotions.S.Gauge.expC_injOn (ε : Fin n → Bool) : ∃ ρ₀ > 0, Set.InjOn (expC ε) (Metric.ball 0 ρ₀) := by sorry
