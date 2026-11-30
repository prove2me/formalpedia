-- Prove2me | Theorems.hex_30.hex_59.Thm_GlobalTheory_inv_le_inv_of_posDef_of_le
-- name    : GlobalTheory.inv_le_inv_of_posDef_of_le
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T04:13:19.343848+00:00
-- url     : https://prove2.me/theorems/3059a7a5-0e60-4ccf-b2d4-255cbbb601b5
-- title:
--   Global Theory: inv le inv of pos Def of le
-- statement:
--   The Global Theory construction uses the inv le inv of pos Def of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/StarInvMulVecDotProductMulVecInvMulVec.lean#L51-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/StarInvMulVecDotProductMulVecInvMulVec.lean#L51-L61

import Mathlib
import Definitions.hex_7e.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_OneLeDetOneAdd
import Definitions.hex_d2.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_StarInvMulVecDotProductMulVecInvMulVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder MatrixOrder
open GlobalTheory
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
variable [DecidableEq n]

theorem GlobalTheory.inv_le_inv_of_posDef_of_le {A B : Matrix n n 𝕜} (hA : A.PosDef) (h : A ≤ B) :
    B⁻¹ ≤ A⁻¹ := by sorry
