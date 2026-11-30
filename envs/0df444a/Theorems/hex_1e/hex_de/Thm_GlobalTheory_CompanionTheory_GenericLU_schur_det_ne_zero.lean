-- Prove2me | Theorems.hex_1e.hex_de.Thm_GlobalTheory_CompanionTheory_GenericLU_schur_det_ne_zero
-- name    : GlobalTheory.CompanionTheory.GenericLU.schur_det_ne_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:19:09.790118+00:00
-- url     : https://prove2.me/theorems/1ede7f22-5294-45e2-8878-f18afb9742e2
-- title:
--   Generic LU: schur det ne zero
-- statement:
--   The Generic LU construction uses the schur det ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GenericLuDecompositionUnique.lean#L32-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GenericLuDecompositionUnique.lean#L32-L67

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericLuDecompositionUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GenericLU

theorem GlobalTheory.CompanionTheory.GenericLU.schur_det_ne_zero {F : Type} [Field F] {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
    (x : Fin n → F) (hA : A.det ≠ 0) (q : Fin (n + 1) → F)
    (hq : ∀ i, q i = A i 0 + ∑ k, A i k.succ * x k) (h0 : q 0 ≠ 0) :
    (Matrix.of fun i j : Fin n => A i.succ j.succ - q i.succ / q 0 * A 0 j.succ).det ≠ 0 := by sorry
