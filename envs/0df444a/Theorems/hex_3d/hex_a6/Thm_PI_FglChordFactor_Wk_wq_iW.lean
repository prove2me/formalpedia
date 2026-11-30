-- Prove2me | Theorems.hex_3d.hex_a6.Thm_PI_FglChordFactor_Wk_wq_iW
-- name    : PI.FglChordFactor.Wk.wq_iW
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T09:43:47.701699+00:00
-- url     : https://prove2.me/theorems/3da6022c-f38c-5e45-975a-6d07f0a5bc3e
-- title:
--   Wk: wq i W
-- statement:
--   The Wk construction uses the wq i W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FormalGroupChords/DerivativeFlog.lean#L83-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FormalGroupChords/DerivativeFlog.lean#L83-L99

import Mathlib
import Definitions.hex_08.hex_03.Def_Formalism_PeriodIntegrals_FglChordFactor
import Definitions.hex_a3.hex_12.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdditiveIntegralGroups_DXEqDerivative
import Definitions.hex_96.hex_dc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdditiveIntegralGroups_DvCoeffMulEqZeroOfLtOrder
import Definitions.hex_5d.hex_d8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdditiveIntegralGroups_GlueHoldsVar
import Definitions.hex_cc.hex_ac.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalGroupChords_NormDeltaWc
import Definitions.hex_b9.hex_b3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalGroupChords_SubstPairSecondVariable
import Definitions.hex_f8.hex_4b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalGroupChords_DerivativeFlog
import Theorems.hex_d3.hex_37.Thm_PI_AddIntG_Wk_inv_mem_SerS
import Theorems.hex_45.hex_f9.Thm_PI_AddIntG_Wk_mem_SerS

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
open PI PI.FglChordFactor PI.FglChordFactor.Wk
open PI.AddIntG.Wk (SerS mem_SerS inv_mem_SerS)
variable {p : ℕ} [Fact p.Prime]

theorem PI.FglChordFactor.Wk.wq_iW {W : WeierstrassCurve ℂ_[p]} {wq : PowerSeries ℂ_[p]} (h : IsWq W wq) :
    PowerSeries.subst (iW W wq) wq = wq * Dser W wq ^ 2 := by sorry
