-- Prove2me | Theorems.hex_40.hex_e5.Thm_PI_SmithWork_eq_blk
-- name    : PI.SmithWork.eq_blk
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:49:47.186621+00:00
-- url     : https://prove2.me/theorems/40e5a744-84c1-5a2a-ac12-03ea9256519c
-- title:
--   Smith Work: eq blk
-- statement:
--   The Smith Work construction uses the eq blk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SmithNormalForm/IsUnitOneAddVecMulVec.lean#L89-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SmithNormalForm/IsUnitOneAddVecMulVec.lean#L89-L94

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

theorem PI.SmithWork.eq_blk (B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (hr : ∀ k : Fin n, B 0 k.succ = 0)
    (hc : ∀ i : Fin n, B i.succ 0 = 0) :
    B = blk (B 0 0) (B.submatrix Fin.succ Fin.succ) := by sorry
