-- Prove2me | Theorems.hex_27.hex_69.Thm_PI_UnitaryGroupMassFormula_HwConjInf_det_lowUni
-- name    : PI.UnitaryGroupMassFormula.HwConjInf.det_lowUni
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T03:34:20.301285+00:00
-- url     : https://prove2.me/theorems/276998a3-5417-46e7-b314-e95dfd3f33fb
-- title:
--   Hw Conj Inf: det low Uni
-- statement:
--   The Hw Conj Inf construction uses the det low Uni property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightConjugacy/DetLowUni.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightConjugacy/DetLowUni.lean#L30-L32

import Mathlib
import Definitions.hex_e7.hex_96.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaN
import Definitions.hex_58.hex_d0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_DetLowUni
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.HwConjInf

theorem PI.UnitaryGroupMassFormula.HwConjInf.det_lowUni {n : ℕ} {L : Matrix (Fin n) (Fin n) ℂ} (h : LowUni L) : L.det = 1 := by sorry
