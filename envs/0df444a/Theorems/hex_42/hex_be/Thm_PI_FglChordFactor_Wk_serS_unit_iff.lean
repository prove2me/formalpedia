-- Prove2me | Theorems.hex_42.hex_be.Thm_PI_FglChordFactor_Wk_serS_unit_iff
-- name    : PI.FglChordFactor.Wk.serS_unit_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T05:29:25.154645+00:00
-- url     : https://prove2.me/theorems/42befab8-8f49-4b32-ad8a-dc04352c5031
-- title:
--   Wk: ser S unit iff
-- statement:
--   The Wk construction uses the ser S unit iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FormalGroupChords/SubstPairSecondVariable.lean#L67-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FormalGroupChords/SubstPairSecondVariable.lean#L67-L70

import Mathlib
import Definitions.hex_08.hex_03.Def_Formalism_PeriodIntegrals_FglChordFactor
import Definitions.hex_30.hex_35.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdditiveIntegralGroups_SubstMem
import Definitions.hex_18.hex_ef.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdditiveIntegralGroups_FormalGroupLawExists
import Definitions.hex_b9.hex_b3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalGroupChords_SubstPairSecondVariable
import Theorems.hex_45.hex_f9.Thm_PI_AddIntG_Wk_mem_SerS
import Theorems.hex_dd.hex_5f.Thm_PI_AddIntG_Wk_mvsubst_mem_SerS
import Theorems.hex_2a.hex_d5.Thm_PI_AddIntG_Wk_subst_mem_SerS
import Theorems.hex_c7.hex_50.Thm_PI_AddIntG_Wk_subst_psubst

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
open PI.AddIntG.Wk (SerS mem_SerS mvsubst_mem_SerS subst_mem_SerS subst_psubst)
variable {p : ℕ} [Fact p.Prime]

theorem PI.FglChordFactor.Wk.serS_unit_iff {S : Subring ℂ_[p]} {f : PowerSeries ℂ_[p]} :
    (f : MvPowerSeries Unit ℂ_[p]) ∈ SerS S Unit ↔ ∀ n, PowerSeries.coeff n f ∈ S := by sorry
