-- Prove2me | Theorems.hex_12.hex_ce.Thm_GlobalTheory_Nef_QuotLine_quot_line_le
-- name    : GlobalTheory.Nef.QuotLine.quot_line_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:55:58.332283+00:00
-- url     : https://prove2.me/theorems/12ce5e4c-5905-51e5-bfda-166a666555f5
-- title:
--   Quot Line: quot line le
-- statement:
--   The Quot Line construction uses the quot line le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotientLineDegreeLeOfTriangularFamily.lean#L46-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotientLineDegreeLeOfTriangularFamily.lean#L46-L187

import Mathlib
import Definitions.hex_d3.hex_85.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_3f.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldOneVariableTranscendentalFiniteAndEStatement
import Definitions.hex_5e.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldPlaceOrderCalculusStatement
import Definitions.hex_40.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldPlaceRestrictionExistsPowStatement
import Definitions.hex_67.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldFiniteSupportSumOrderEqZeroStatement
import Definitions.hex_2c.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdmissibleAdelicMatrixFamilyPullbackExtensionStatement
import Definitions.hex_80.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleAdelicMatrixFamilyOrdersFiniteStatement
import Definitions.hex_cb.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicMatrixDegreeLeTwoMulOfUpperTriangularStatement
import Definitions.hex_84.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientLineDegreeLeOfTriangularFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped IntermediateField Polynomial RatFunc
open GlobalTheory.Nef Matrix
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Nef GlobalTheory.Nef.QuotLine
variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem GlobalTheory.Nef.QuotLine.quot_line_le : ∀ (k F : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F], IsFF k F →
  ∀ (r : ℕ) (g : Place k F → Matrix (Fin (r + 1)) (Fin (r + 1)) F), admitted g → (∀ (v : Place k F) (i : Fin r), g v i.succ 0 = 0) → admitted (fun v => (g v).submatrix Fin.succ Fin.succ) → ∀ b : ℝ, LinesLE g b → LinesLE (fun v => (g v).submatrix Fin.succ Fin.succ) (2 * b - (∑ᶠ v, ord v (g v 0 0) : ℤ)) := by sorry
