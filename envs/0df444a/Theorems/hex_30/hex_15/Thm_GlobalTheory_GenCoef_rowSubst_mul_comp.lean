-- Prove2me | Theorems.hex_30.hex_15.Thm_GlobalTheory_GenCoef_rowSubst_mul_comp
-- name    : GlobalTheory.GenCoef.rowSubst_mul_comp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T12:26:08.735494+00:00
-- url     : https://prove2.me/theorems/3015b649-4cda-58c1-851c-a4acc78d273a
-- title:
--   Gen Coef: row Subst mul comp
-- statement:
--   The Gen Coef construction uses the row Subst mul comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RowSubstDualWeylExpressibleMatrixMulClosed.lean#L9-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RowSubstDualWeylExpressibleMatrixMulClosed.lean#L9-L19

import Mathlib
import Definitions.hex_57.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowSubst
import Definitions.hex_d5.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowSubstDualWeylExpressibleMatrixMulClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility GlobalTheory.GenCoef
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GenCoef

theorem GlobalTheory.GenCoef.rowSubst_mul_comp (O : Type) [CommRing O] (N : ℕ) (R : Type) [CommRing R] [Algebra O R]
    (Y Y' : Matrix (Fin N) (Fin N) R) (f : MvPolynomial (Fin N × Fin N) O) :
    rowSubst O N R (Y * Y') f = rowSubst R N R Y' (rowSubst O N R Y f) := by sorry
