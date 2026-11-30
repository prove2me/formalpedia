-- Prove2me | Theorems.hex_06.hex_a2.Thm_PI_OrbJet_JetTdeg_embDomain
-- name    : PI.OrbJet.JetTdeg_embDomain
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:47:29.381929+00:00
-- url     : https://prove2.me/theorems/06a2c81c-6c90-5a69-bebc-85221edb4b15
-- title:
--   Orb Jet: Jet Tdeg emb Domain
-- statement:
--   The Orb Jet construction uses the Jet Tdeg emb Domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitRestrictionDegreeOne/Lemmas.lean#L75-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitRestrictionDegreeOne/Lemmas.lean#L75-L78

import Definitions.hex_71.hex_06.Def_Formalism_PeriodIntegrals_OrbRestrOne
import Definitions.hex_b1.hex_3b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_KillSubst
import Definitions.hex_af.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitRestrictionDegreeOne_Lemmas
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
open PI PI.OrbJet
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G
open MvPowerSeries PI.OrbShared
variable {D : D7}

theorem PI.OrbJet.JetTdeg_embDomain {α β : Type*} (f : α ↪ β) (m : α →₀ ℕ) :
    JetTdeg (Finsupp.embDomain f m) = JetTdeg m := by sorry
