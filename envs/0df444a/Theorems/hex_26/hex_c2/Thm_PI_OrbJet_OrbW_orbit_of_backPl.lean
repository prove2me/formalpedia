-- Prove2me | Theorems.hex_26.hex_c2.Thm_PI_OrbJet_OrbW_orbit_of_backPl
-- name    : PI.OrbJet.OrbW.orbit_of_backPl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:47:58.655131+00:00
-- url     : https://prove2.me/theorems/26c22053-6bf8-58bf-a20c-80aa69183f42
-- title:
--   Orb W: orbit of back Pl
-- statement:
--   The Orb W construction uses the orbit of back Pl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitPowerSeriesCoefficients/OrbEmb.lean#L52-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitPowerSeriesCoefficients/OrbEmb.lean#L52-L68

import Definitions.hex_e7.hex_53.Def_Formalism_PeriodIntegrals_OrbRestr
import Definitions.hex_52.hex_e2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_OrbEmb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open PI PI.OrbJet PI.OrbJet.OrbW
open Formalism.BasicNotions Formalism.MainNotions.G MvPowerSeries Finsupp PI.OrbJet

theorem PI.OrbJet.OrbW.orbit_of_backPl (D : D7) (p : ℕ) (z y : Pl D) (s : ZMod (nP D p)) (e : ℕ)
    (h : backPl D p y e = orbMap D p z s) : ∃ s', orbMap D p z s' = y := by sorry
