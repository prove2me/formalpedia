-- Prove2me | Theorems.hex_35.hex_09.Thm_PI_UnitaryGroupMassFormula_HwConjInf_tendsto_add_smul
-- name    : PI.UnitaryGroupMassFormula.HwConjInf.tendsto_add_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T03:54:49.656703+00:00
-- url     : https://prove2.me/theorems/35092455-ce01-43e6-8249-b60b35cf34fc
-- title:
--   Hw Conj Inf: tendsto add smul
-- statement:
--   The Hw Conj Inf construction uses the tendsto add smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightConjugacy/GLDense.lean#L44-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightConjugacy/GLDense.lean#L44-L50

import Definitions.hex_58.hex_d0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_DetLowUni
import Definitions.hex_7e.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_GLDense
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.HwConjInf

theorem PI.UnitaryGroupMassFormula.HwConjInf.tendsto_add_smul {n : ℕ} (g : Matrix (Fin n) (Fin n) ℂ) :
    Tendsto (fun x : ℂ => g + x • (1 : Matrix (Fin n) (Fin n) ℂ)) (𝓝[≠] 0) (𝓝 g) := by sorry
