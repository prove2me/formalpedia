-- Prove2me | Theorems.hex_25.hex_84.Thm_PI_NRL_star_sqrtMinusD
-- name    : PI.NRL.star_sqrtMinusD
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T16:42:15.557795+00:00
-- url     : https://prove2.me/theorems/2584a7a8-5fa0-5a2c-b750-789adae6a92f
-- title:
--   NRL: star sqrt Minus D
-- statement:
--   The NRL construction uses the star sqrt Minus D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NormRepresentationLift/StarSqrtMinusD.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NormRepresentationLift/StarSqrtMinusD.lean#L20-L24

import Mathlib
import Definitions.hex_24.hex_2e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_NormRepStepOfTrace
import Definitions.hex_04.hex_e9.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_DiscrB
import Definitions.hex_ae.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_StarSqrtMinusD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate
open PI PI.NRL
open NumberField Formalism.BasicNotions Formalism.FrobeniusOrbits Polynomial
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.NRL.star_sqrtMinusD (D : D7) : star D.host.sqrtMinusD = -D.host.sqrtMinusD := by sorry
