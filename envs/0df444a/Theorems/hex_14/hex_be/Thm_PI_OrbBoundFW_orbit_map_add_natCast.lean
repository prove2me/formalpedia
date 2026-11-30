-- Prove2me | Theorems.hex_14.hex_be.Thm_PI_OrbBoundFW_orbit_map_add_natCast
-- name    : PI.OrbBoundFW.orbit_map_add_natCast
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:24:11.408052+00:00
-- url     : https://prove2.me/theorems/14be0cbd-c092-58c2-ae38-17ff450df065
-- title:
--   Orb Bound FW: orbit map add nat Cast
-- statement:
--   The Orb Bound FW construction uses the orbit map add nat Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitValuationBounds/SummableTruncatedGeometric.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitValuationBounds/SummableTruncatedGeometric.lean#L13-L16

import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_63.hex_ef.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitValuationBounds_SummableTruncatedGeometric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.OrbitPlaces
open PI PI.OrbBoundFW
variable {D : D7} {L : SizeData₂ D}

theorem PI.OrbBoundFW.orbit_map_add_natCast (D : D7) (p : ℕ) (z : Pl D) (s : ZMod (nP D p)) (e : ℕ) :
    orbMap D p z (s + (e : ZMod (nP D p))) = posPl D p (orbMap D p z s) e := by sorry
