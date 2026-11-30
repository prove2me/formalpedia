-- Prove2me | Theorems.hex_27.hex_02.Thm_UpperTheory_GalS_Dbl_hankel_zero
-- name    : UpperTheory.GalS.Dbl.hankel_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:07:26.949874+00:00
-- url     : https://prove2.me/theorems/27025c84-1745-485a-b875-74e165b5ac95
-- title:
--   Dbl: hankel zero
-- statement:
--   The Dbl construction uses the hankel zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/SpanMulMem.lean#L60-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/SpanMulMem.lean#L60-L82

import Mathlib
import Definitions.hex_2f.hex_9e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_SpanMulMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalS UpperTheory.GalS.Dbl
open Polynomial Matrix

theorem UpperTheory.GalS.Dbl.hankel_zero {K : Type} [Field K] {n d u : ℕ} (h : d + u < n) (A : Matrix (Fin d) (Fin d) K)
    (B : Matrix (Fin u) (Fin u) K) :
    (Matrix.of fun i j : Fin n => 2 * (A ^ ((i : ℕ) + j)).trace + (B ^ ((i : ℕ) + j)).trace).det = 0 := by sorry
