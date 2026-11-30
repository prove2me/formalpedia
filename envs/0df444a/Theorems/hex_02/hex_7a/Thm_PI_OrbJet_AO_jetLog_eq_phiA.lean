-- Prove2me | Theorems.hex_02.hex_7a.Thm_PI_OrbJet_AO_jetLog_eq_phiA
-- name    : PI.OrbJet.AO.jetLog_eq_phiA
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:46:57.109959+00:00
-- url     : https://prove2.me/theorems/027af7af-6d3a-569a-ad7f-cc0ba5bf36f6
-- title:
--   AO: jet Log eq phi A
-- statement:
--   The AO construction uses the jet Log eq phi A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetLogarithm/ConstantCoeffZeroOfBoundTwo.lean#L94-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetLogarithm/ConstantCoeffZeroOfBoundTwo.lean#L94-L97

import Definitions.hex_a8.hex_b9.Def_Formalism_PeriodIntegrals_OrbAddOne
import Definitions.hex_05.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_JetRen
import Definitions.hex_6f.hex_00.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetLogarithm_ProdMonomialOne
import Definitions.hex_fc.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetLogarithm_ApplyAt0EqZeroOfOrder
import Definitions.hex_fc.hex_56.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetLogarithm_ConstantCoeffZeroOfBoundTwo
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
open PI PI.OrbJet PI.OrbJet.AO
open MvPowerSeries Formalism.BasicNotions Formalism.MainNotions.G PI.OrbJet.OJ
variable {p : ℕ} [Fact p.Prime]

theorem PI.OrbJet.AO.jetLog_eq_phiA (N0 N1 : ℕ) (c : ℂ_[p]) :
    (fun v : ZMod 1 × Fin N0 × Fin N1 => C c * jetLogG p 1 v) = phiA p c := by sorry
