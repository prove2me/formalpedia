-- Prove2me | Theorems.hex_16.hex_ec.Thm_PI_OrbJet_OrbW_orbitRestriction
-- name    : PI.OrbJet.OrbW.orbitRestriction
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:47:59.198125+00:00
-- url     : https://prove2.me/theorems/16ec4348-fb63-5d11-8478-4adf30279471
-- title:
--   Orb W: orbit Restriction
-- statement:
--   The Orb W construction uses the orbit Restriction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetRestriction/OrbitRestriction.lean#L11-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetRestriction/OrbitRestriction.lean#L11-L25

import Definitions.hex_40.hex_c7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetRestriction_RestrictedJetEquation
import Definitions.hex_60.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetRestriction_OrbitRestriction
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
open Formalism.BasicNotions Formalism.MainNotions.G MvPowerSeries Finsupp PI.OrbJet PI.OrbShared

theorem PI.OrbJet.OrbW.orbitRestriction : ∀ (D : Formalism.BasicNotions.D7) (E : PI.OrbJet.Ent D), PI.OrbJet.OrbitRestriction E := by sorry
