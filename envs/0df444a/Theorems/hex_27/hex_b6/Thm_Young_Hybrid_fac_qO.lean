-- Prove2me | Theorems.hex_27.hex_b6.Thm_Young_Hybrid_fac_qO
-- name    : Young.Hybrid.fac_qO
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:45.506956+00:00
-- url     : https://prove2.me/theorems/27b6dbb1-f7e6-5b44-bfd9-be1391c322b6
-- title:
--   Lemma fac_qO (module QSplit)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem fac_qO : (qO q₁ q₂).factorization p =
--       if q₂.factorization p = 0 then q₁.factorization p else 0
--   ```
--
--   It is used in the proofs of `Young.Hybrid.outer_mul`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `QSplit`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/QSplit.lean#L91-L93

import Definitions.hex_e4.hex_f5.Def_Young_Hybrid_QSplit
import Mathlib

open Finset
open Young
open Young.Hybrid
variable {q₁ q₂ : ℕ} (p : ℕ)

theorem Young.Hybrid.fac_qO : (qO q₁ q₂).factorization p =
    if q₂.factorization p = 0 then q₁.factorization p else 0 := by sorry
