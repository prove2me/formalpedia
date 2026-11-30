-- Prove2me | Theorems.hex_12.hex_96.Thm_GlobalTheory_rectId_eq_fromCols
-- name    : GlobalTheory.rectId_eq_fromCols
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:41:35.571821+00:00
-- url     : https://prove2.me/theorems/12966ecc-c53a-4eb8-aef5-1457302767a8
-- title:
--   Global Theory: rect Id eq from Cols
-- statement:
--   The Global Theory construction uses the rect Id eq from Cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryConjugateMatrixFamily.lean#L7-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryConjugateMatrixFamily.lean#L7-L17

import Mathlib
import Definitions.hex_9f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryConjugateMatrixFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory

theorem GlobalTheory.rectId_eq_fromCols (R : Type) [Semiring R] (N r : ℕ) :
    (Matrix.of fun (j : Fin N) (k : Fin (N + r)) => if (j : ℕ) = (k : ℕ) then (1 : R) else 0)
      = (Matrix.fromCols (1 : Matrix (Fin N) (Fin N) R) (0 : Matrix (Fin N) (Fin r) R)).submatrix
          id finSumFinEquiv.symm := by sorry
