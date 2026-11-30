-- Prove2me | Theorems.hex_3d.hex_80.Thm_PI_UnitaryGroupMassFormula_HwConjInf_upper_inv
-- name    : PI.UnitaryGroupMassFormula.HwConjInf.upper_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:08:29.21049+00:00
-- url     : https://prove2.me/theorems/3d805b1f-75a9-4502-9a05-1049a67f28ff
-- title:
--   Hw Conj Inf: upper inv
-- statement:
--   The Hw Conj Inf construction uses the upper inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightConjugacy/ConjugationSwap.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightConjugacy/ConjugationSwap.lean#L13-L16

import Definitions.hex_29.hex_4e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_LongestElementTranspose
import Definitions.hex_4c.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_ConjugationSwap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.L2.NG ReciprocityTheory.Aut Formalism.AUTREP Matrix
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.HwConjInf
variable {n : ℕ}

theorem PI.UnitaryGroupMassFormula.HwConjInf.upper_inv (U : GL (Fin n) ℂ) (hU : U.val.BlockTriangular id) : (U⁻¹).val.BlockTriangular id := by sorry
