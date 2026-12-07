-- Prove2me | Theorems.hex_13.hex_89.Thm_GlobalTheory_T_adicCompletion_distribHaarChar_eq_absHalf_sq
-- name    : GlobalTheory.T.adicCompletion_distribHaarChar_eq_absHalf_sq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:59:21.95314+00:00
-- url     : https://prove2.me/theorems/1389257d-f4c8-5ad9-a356-fdbb1a306bcb
-- title:
--   T: adic Completion distrib Haar Char eq abs Half sq
-- statement:
--   The T construction uses the adic Completion distrib Haar Char eq abs Half sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdicCompletionDistribHaarCharEqAbsHalfSqStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdicCompletionDistribHaarCharEqAbsHalfSqStatement.lean#L9-L10

import Mathlib
import Definitions.hex_16.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdicCompletionDistribHaarCharEqAbsHalfSq
import Mathlib
import Definitions.hex_66.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParP
import Definitions.hex_e3.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdicCompletionDistribHaarCharEqAbsHalfSqStatement
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.adicCompletion_distribHaarChar_eq_absHalf_sq : ∀ (E : Type) [Field E] [NumberField E] (w : Pl E) (x : w.adicCompletion E) (hx : x ≠ 0), (((MeasureTheory.distribHaarChar (w.adicCompletion E) (Units.mk0 x hx) : NNReal) : ℝ) : ℂ) = absHalf w x ^ 2 := by sorry
