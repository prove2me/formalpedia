-- Prove2me | Theorems.hex_36.hex_5e.Thm_PI_OrbJet_AU_pE_apply
-- name    : PI.OrbJet.AU.pE_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:47:30.103893+00:00
-- url     : https://prove2.me/theorems/365e0fa9-6b65-5b43-92a8-e266f08bcdc4
-- title:
--   AU: p E apply
-- statement:
--   The AU construction uses the p E apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetDegreeBound/JetTdegEqDegree.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetDegreeBound/JetTdegEqDegree.lean#L19-L20

import Definitions.hex_6c.hex_2d.Def_Formalism_PeriodIntegrals_OrbAddUp
import Definitions.hex_52.hex_e2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_OrbEmb
import Definitions.hex_13.hex_76.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_SolvableEquivalenceOfBaseChange
import Definitions.hex_df.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_ExpSum
import Definitions.hex_05.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_JetRen
import Definitions.hex_5e.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetDegreeBound_JetTdegEqDegree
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
open PI PI.OrbJet PI.OrbJet.AU
open Formalism.BasicNotions Formalism.MainNotions.G MvPowerSeries Finsupp PI.OrbJet PI.OrbJet.OrbW PI.OrbShared

theorem PI.OrbJet.AU.pE_apply (D : D7) (p : ℕ) (r : Pl D) (γ : Type) (v : ZMod (nP D p) × γ) :
    pE D p r γ v = (orbMap D p r v.1, v.2) := by sorry
