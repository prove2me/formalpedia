-- Prove2me | Theorems.hex_46.hex_b7.Thm_PI_NRL_star_emb
-- name    : PI.NRL.star_emb
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T16:42:28.258548+00:00
-- url     : https://prove2.me/theorems/46b7818c-60fd-5926-8793-f88c1b075264
-- title:
--   NRL: star emb
-- statement:
--   The NRL construction uses the star emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NormRepresentationLift/StarSqrtMinusD.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NormRepresentationLift/StarSqrtMinusD.lean#L15-L18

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

theorem PI.NRL.star_emb (D : D7) (x : D.host.E) : D.host.φ₀ (star x) = conj (D.host.φ₀ x) := by sorry
