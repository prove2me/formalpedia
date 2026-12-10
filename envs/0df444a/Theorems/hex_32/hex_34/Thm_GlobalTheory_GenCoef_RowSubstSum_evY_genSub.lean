-- Prove2me | Theorems.hex_32.hex_34.Thm_GlobalTheory_GenCoef_RowSubstSum_evY_genSub
-- name    : GlobalTheory.GenCoef.RowSubstSum.evY_genSub
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T12:22:46.298541+00:00
-- url     : https://prove2.me/theorems/3234f668-c62a-57ca-8dd5-ea8740fa0ced
-- title:
--   Row Subst Sum: ev Y gen Sub
-- statement:
--   The Row Subst Sum construction uses the ev Y gen Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixRowSubstitutionPolyEqEvalGenericRowSubstit.lean#L15-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixRowSubstitutionPolyEqEvalGenericRowSubstit.lean#L15-L27

import Mathlib
import Definitions.hex_57.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowSubst
import Definitions.hex_ba.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixRowSubstitutionPolyEqEvalGenericRowSubstit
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
open GlobalTheory GlobalTheory.GenCoef GlobalTheory.GenCoef.RowSubstSum

theorem GlobalTheory.GenCoef.RowSubstSum.evY_genSub (O : Type) [CommRing O] (N : ℕ) (R : Type) [CommRing R] [Algebra O R] (Y : Matrix (Fin N) (Fin N) R)
    (f : MvPolynomial (Fin N × Fin N) O) : evY O N R Y (GlobalTheory.HighWt.genSub O N f) = rowSubst O N R Y f := by sorry
