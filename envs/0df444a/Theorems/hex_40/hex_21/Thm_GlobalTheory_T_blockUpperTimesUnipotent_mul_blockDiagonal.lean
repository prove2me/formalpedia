-- Prove2me | Theorems.hex_40.hex_21.Thm_GlobalTheory_T_blockUpperTimesUnipotent_mul_blockDiagonal
-- name    : GlobalTheory.T.blockUpperTimesUnipotent_mul_blockDiagonal
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T20:52:26.412967+00:00
-- url     : https://prove2.me/theorems/4021f985-d43f-5b8e-800c-f66f3b18499b
-- title:
--   T: block Upper Times Unipotent mul block Diagonal
-- statement:
--   The T construction uses the block Upper Times Unipotent mul block Diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockUpperTimesUnipotentMulBlockDiagonalStatement.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockUpperTimesUnipotentMulBlockDiagonalStatement.lean#L8-L12

import Mathlib
import Definitions.hex_e4.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUpperTimesUnipotentMulBlockDiagonal
import Definitions.hex_83.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DgMatOne
import Definitions.hex_f7.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUpperTimesUnipotentMulBlockDiagonalStatement
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.BCT.CtLevel
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.blockUpperTimesUnipotent_mul_blockDiagonal : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (a b n : ℕ) (h : a + b = n) (w : Pl E)
    (m k : GLw a w × GLw b w) (X : Matrix (Fin a) (Fin b) (w.adicCompletion E)),
    blk h w (k * m) X = dgM h w k * blk h w m X ∧
      blk h w (m * k) X = blk h w m (k.1.val * X * (k.2⁻¹).val) * dgM h w k := by sorry
