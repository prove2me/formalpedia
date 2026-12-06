-- Prove2me | Theorems.hex_14.hex_a5.Thm_GlobalTheory_AbsHalf_ordL_mul
-- name    : GlobalTheory.AbsHalf.ordL_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T18:47:28.81675+00:00
-- url     : https://prove2.me/theorems/14a5a8b8-f685-5c1c-894a-c00b1cdfa753
-- title:
--   Abs Half: ord L mul
-- statement:
--   The Abs Half construction uses the ord L mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsHalfMulAndAbsHalfNegOne.lean#L9-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsHalfMulAndAbsHalfNegOne.lean#L9-L20

import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_32.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsHalfMulAndAbsHalfNegOne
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
noncomputable section
open GlobalTheory GlobalTheory.AbsHalf

theorem GlobalTheory.AbsHalf.ordL_mul {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] (x y : L) (hx : x ≠ 0) (hy : y ≠ 0) :
    ordL (x * y) = ordL x + ordL y := by sorry
