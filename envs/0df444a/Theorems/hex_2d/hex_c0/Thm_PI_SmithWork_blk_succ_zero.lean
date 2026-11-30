-- Prove2me | Theorems.hex_2d.hex_c0.Thm_PI_SmithWork_blk_succ_zero
-- name    : PI.SmithWork.blk_succ_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T05:25:33.132578+00:00
-- url     : https://prove2.me/theorems/2dc0bd57-a2d2-4b2f-ac44-11711de0490e
-- title:
--   Smith Work: blk succ zero
-- statement:
--   The Smith Work construction uses the blk succ zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SmithNormalForm/IsUnitOneAddVecMulVec.lean#L68-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SmithNormalForm/IsUnitOneAddVecMulVec.lean#L68-L69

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
variable {n : ℕ}

theorem PI.SmithWork.blk_succ_zero (b : R) (D : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    blk b D i.succ 0 = 0 := by sorry

attribute [defeq] PI.SmithWork.blk_succ_zero
