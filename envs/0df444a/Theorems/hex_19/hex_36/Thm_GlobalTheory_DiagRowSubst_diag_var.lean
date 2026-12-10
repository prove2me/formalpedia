-- Prove2me | Theorems.hex_19.hex_36.Thm_GlobalTheory_DiagRowSubst_diag_var
-- name    : GlobalTheory.DiagRowSubst.diag_var
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T12:49:22.17148+00:00
-- url     : https://prove2.me/theorems/19361500-391a-51cd-b1c2-ee87ddb486b3
-- title:
--   Diag Row Subst: diag var
-- statement:
--   The Diag Row Subst construction uses the diag var property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixRowSubstitutionPolyDiagonalEqSumComponents.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixRowSubstitutionPolyDiagonalEqSumComponents.lean#L9-L11

import Mathlib
import Definitions.hex_57.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowSubst
import Definitions.hex_8a.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixRowSubstitutionPolyDiagonalEqSumComponents
import Theorems.hex_d4.hex_74.Thm_GlobalTheory_IsLogBounded_diagonal
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open GlobalTheory GlobalTheory.DiagRowSubst

theorem GlobalTheory.DiagRowSubst.diag_var (N : ℕ) (R : Type) [CommRing R] (d : Fin N → R) (v : Fin N × Fin N) :
    (∑ b : Fin N, C (Matrix.diagonal d v.1 b) * X (b, v.2) : MvPolynomial (Fin N × Fin N) R) = C (d v.1) * X v := by sorry
