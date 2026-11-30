-- Prove2me | Theorems.hex_0d.hex_de.Thm_Formalism_MainNotions_S_Gauge_setForm0
-- name    : Formalism.MainNotions.S.Gauge.setForm0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:37:54.889266+00:00
-- url     : https://prove2.me/theorems/0dde33e5-7d94-5b25-941f-c0fa4996acc2
-- title:
--   Gauge: set Form0
-- statement:
--   The Gauge construction uses the set Form0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SGaugeCdPfL.lean#L13-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SGaugeCdPfL.lean#L13-L102

import Definitions.hex_fb.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensPf
import Definitions.hex_2b.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeCdPfB
import Definitions.hex_30.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeCdPfL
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

theorem Formalism.MainNotions.S.Gauge.setForm0 (ε : Fin n → Bool) : ∃ c : ℝ, 0 < c ∧ ∃ s : ℝ, 0 < s ∧ Set.InjOn (expC ε) (Metric.ball 0 s) ∧
    ∀ T : Set (EL ε), T ⊆ Metric.ball 0 s → MeasurableSet T →
      Formalism.REAL.muG ε (expC ε '' T) = ENNReal.ofReal c * ∫⁻ t in T, jd ε t := by sorry
