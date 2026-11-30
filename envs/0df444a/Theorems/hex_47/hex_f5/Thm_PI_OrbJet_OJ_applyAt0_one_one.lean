-- Prove2me | Theorems.hex_47.hex_f5.Thm_PI_OrbJet_OJ_applyAt0_one_one
-- name    : PI.OrbJet.OJ.applyAt0_one_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:47:30.045672+00:00
-- url     : https://prove2.me/theorems/47f55d77-50e1-536a-84d0-56f3c783db1f
-- title:
--   OJ: apply At0 one one
-- statement:
--   The OJ construction uses the apply At0 one one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitPowerSeriesCoefficients/JetMul.lean#L158-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitPowerSeriesCoefficients/JetMul.lean#L158-L161

import Definitions.hex_da.hex_a6.Def_Formalism_PeriodIntegrals_OrbJetBase
import Definitions.hex_f7.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_JetMul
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
open PI PI.OrbJet PI.OrbJet.OJ
variable {Lt : Type} [Fintype Lt] [DecidableEq Lt] {N0 N1 : ℕ} (l : ℕ) [Fact l.Prime]

theorem PI.OrbJet.OJ.applyAt0_one_one :
    applyAt0 N0 N1 l (1 : MvPowerSeries (Lt × Fin N0 × Fin N1) ℂ_[l]) 1 = 1 := by sorry
