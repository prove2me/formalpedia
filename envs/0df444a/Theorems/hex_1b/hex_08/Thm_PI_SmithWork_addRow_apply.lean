-- Prove2me | Theorems.hex_1b.hex_08.Thm_PI_SmithWork_addRow_apply
-- name    : PI.SmithWork.addRow_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:49:59.309888+00:00
-- url     : https://prove2.me/theorems/1b08e437-7c72-4854-bce7-698a99eaa85c
-- title:
--   Smith Work: add Row apply
-- statement:
--   The Smith Work construction uses the add Row apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SmithNormalForm/IsUnitOneAddVecMulVec.lean#L41-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SmithNormalForm/IsUnitOneAddVecMulVec.lean#L41-L44

import Mathlib
import Definitions.hex_54.hex_82.Def_Formalism_PeriodIntegrals_SmithMat
import Definitions.hex_0a.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SmithNormalForm_IsUnitOneAddVecMulVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.SmithWork
open Matrix
variable {R : Type*} [CommRing R]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem PI.SmithWork.addRow_apply (t : ι → R) (i : ι) (B : Matrix ι ι R) (a c : ι) :
    ((1 + vecMulVec t (Pi.single i 1)) * B) a c = B a c + t a * B i c := by sorry
