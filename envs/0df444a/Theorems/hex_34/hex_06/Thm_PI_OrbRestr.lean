-- Prove2me | Theorems.hex_34.hex_06.Thm_PI_OrbRestr
-- name    : PI.OrbRestr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:07:49.421959+00:00
-- url     : https://prove2.me/theorems/3406b299-0936-5f04-abf0-573318b40679
-- title:
--   PI: Orb Restr
-- statement:
--   The PI construction uses the Orb Restr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/OrbRestr.lean#L4-L5
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/OrbRestr.lean#L4-L5

import Definitions.hex_e7.hex_53.Def_Formalism_PeriodIntegrals_OrbRestr
import Definitions.hex_60.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetRestriction_OrbitRestriction
import Definitions.hex_1c.hex_28.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_OrbRestr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem PI.OrbRestr : ∀ (D : Formalism.BasicNotions.D7) (E : PI.OrbJet.Ent D), PI.OrbJet.OrbitRestriction E := by sorry
