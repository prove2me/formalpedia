-- Prove2me | Theorems.hex_20.hex_f0.Thm_GlobalTheory_TriDiagFrames_diag_mul
-- name    : GlobalTheory.TriDiagFrames.diag_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:48:19.931027+00:00
-- url     : https://prove2.me/theorems/20f0a1cf-e06f-44d8-b7a0-78119f7d8f03
-- title:
--   Tri Diag Frames: diag mul
-- statement:
--   The Tri Diag Frames construction uses the diag mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockTriangularIntegralGramUnitDet.lean#L58-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockTriangularIntegralGramUnitDet.lean#L58-L65

import Mathlib
import Definitions.hex_91.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockTriangularIntegralGramUnitDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open GlobalTheory.TriDiagFrames
variable {K : Type} [Field K]

theorem GlobalTheory.TriDiagFrames.diag_mul {N : ℕ} (A B : Matrix (Fin N) (Fin N) K) (hA : A.BlockTriangular id)
    (hB : B.BlockTriangular id) (i : Fin N) : (A * B) i i = A i i * B i i := by sorry
