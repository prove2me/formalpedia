-- Prove2me | Theorems.hex_28.hex_4d.Thm_PI_OrbBoundFW_wOrb_pos
-- name    : PI.OrbBoundFW.wOrb_pos
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:28:20.680907+00:00
-- url     : https://prove2.me/theorems/284d8e7d-84d7-4927-afc6-93ec2e9dcd3a
-- title:
--   Orb Bound FW: w Orb pos
-- statement:
--   The Orb Bound FW construction uses the w Orb pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitValuationBounds/HidaSetting.lean#L54-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitValuationBounds/HidaSetting.lean#L54-L57

import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_9b.hex_e3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitValuationBounds_HidaSetting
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

theorem PI.OrbBoundFW.wOrb_pos {X : Inst D L} {E : Ent D} (hS : Shape D L X E) (p : ℕ) {i : ℕ} (hi : i < D.R.m) (z : Pl D)
    (s : ZMod (nP D p)) : 0 < wOrb D p i z s := by sorry
