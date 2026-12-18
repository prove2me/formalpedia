-- Prove2me | Theorems.hex_1d.hex_7a.Thm_GlobalTheory_TriFrame_matNorm_mul_of_integral
-- name    : GlobalTheory.TriFrame.matNorm_mul_of_integral
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-17T22:40:24.502881+00:00
-- url     : https://prove2.me/theorems/1d7a5179-038a-54d9-81c1-4c59836d2e0c
-- title:
--   Tri Frame: mat Norm mul of integral
-- statement:
--   The Tri Frame construction uses the mat Norm mul of integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixNormInvariantUnimodular.lean#L28-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixNormInvariantUnimodular.lean#L28-L40

import Mathlib
import Definitions.hex_6b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTriSelf
import Definitions.hex_46.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixNormInvariantUnimodular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.TriFrame
open GlobalTheory GlobalTheory.TriFrame

theorem GlobalTheory.TriFrame.matNorm_mul_of_integral {C : Type} [NormedField C] [IsUltrametricDist C] {r : ℕ}
    (Q Q' N : Matrix (Fin r) (Fin r) C) (hQQ : Q' * Q = 1) (hQ : ∀ l k, ‖Q l k‖ ≤ 1)
    (hQ' : ∀ l k, ‖Q' l k‖ ≤ 1) (i : Fin r) : matNorm (Q * N) i = matNorm N i := by sorry
