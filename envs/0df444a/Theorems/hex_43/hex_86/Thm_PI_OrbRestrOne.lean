-- Prove2me | Theorems.hex_43.hex_86.Thm_PI_OrbRestrOne
-- name    : PI.OrbRestrOne
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:01:57.743681+00:00
-- url     : https://prove2.me/theorems/4386e1ed-a32c-556c-8d61-7445b3938616
-- title:
--   PI: Orb Restr One
-- statement:
--   The PI construction uses the Orb Restr One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/OrbRestrOne.lean#L3-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/OrbRestrOne.lean#L3-L14

import Definitions.hex_5a.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitRestrictionDegreeOne_RestrictedSingleJetEquation
import Definitions.hex_e3.hex_ef.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_OrbRestrOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem PI.OrbRestrOne : ∀ (D : Formalism.BasicNotions.D7) (E : PI.OrbJet.Ent D), PI.OrbJet.OrbitRestrictionAtConjugate E := by sorry
