-- Prove2me | Theorems.hex_27.hex_4b.Thm_GlobalTheory_BlockChTwoSum_posDef_mul_mul_conjTranspose
-- name    : GlobalTheory.BlockChTwoSum.posDef_mul_mul_conjTranspose
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:56:36.524058+00:00
-- url     : https://prove2.me/theorems/274b4e3c-fed7-50f6-b01f-a832dd4eeb39
-- title:
--   Block Ch Two Sum: pos Def mul mul conj Transpose
-- statement:
--   The Block Ch Two Sum construction uses the pos Def mul mul conj Transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockCurvaturePeriodFormula.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockCurvaturePeriodFormula.lean#L28-L30

import Mathlib
import Definitions.hex_80.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtFormAdjEqNegSecondForm
import Definitions.hex_bb.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockModelPosFrameBound
import Definitions.hex_ae.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChTwoInvOfIsSymm
import Definitions.hex_4a.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChTwoBlockDiagonalSumStatement
import Definitions.hex_e4.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChTwoImaginaryPartSymmetricZeroStatement
import Definitions.hex_dd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOnFderiv
import Definitions.hex_a7.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockCurvaturePeriodFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology GlobalTheory.HermFrame
open scoped ComplexOrder
open GlobalTheory GlobalTheory.BlockChTwoSum
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

theorem GlobalTheory.BlockChTwoSum.posDef_mul_mul_conjTranspose {m n : Type} [Fintype m] [Fintype n] {M : Matrix n n ℂ} (hM : M.PosDef)
    {P : Matrix m n ℂ} (hP : LinearIndependent ℂ P) : (P * M * Pᴴ).PosDef := by sorry
