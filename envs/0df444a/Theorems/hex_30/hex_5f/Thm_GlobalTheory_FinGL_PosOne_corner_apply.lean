-- Prove2me | Theorems.hex_30.hex_5f.Thm_GlobalTheory_FinGL_PosOne_corner_apply
-- name    : GlobalTheory.FinGL.PosOne.corner_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T05:45:13.831126+00:00
-- url     : https://prove2.me/theorems/305f8e80-31d6-474c-b48f-c97b2789215f
-- title:
--   Pos One: corner apply
-- statement:
--   The Pos One construction uses the corner apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricPositionCharMultiplicityEqSumDegenerate.lean#L179-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricPositionCharMultiplicityEqSumDegenerate.lean#L179-L181

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_9b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankMirabolicWhittakerEigenspaceStatement
import Definitions.hex_d8.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricPositionCharMultiplicityEqSumDegenerate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.PosOne
open GlobalTheory.FinGL Formalism.L2.DIV Module Matrix
variable {F : Type} [Field F] {r : ℕ}

theorem GlobalTheory.FinGL.PosOne.corner_apply {k : ℕ} (h : k + 1 ≤ r) (g : tailUnip F r k) (i j : Fin (k + 1)) :
    ((corner h g : GL (Fin (k + 1)) F) : Matrix (Fin (k + 1)) (Fin (k + 1)) F) i j =
      ((g : GL (Fin r) F) : Matrix (Fin r) (Fin r) F) (Fin.castLE h i) (Fin.castLE h j) := by sorry
