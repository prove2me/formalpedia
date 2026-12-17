-- Prove2me | Theorems.hex_02.hex_cd.Thm_Young_Hybrid_prodChar_comm_apply
-- name    : Young.Hybrid.prodChar_comm_apply
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:18:52.490964+00:00
-- url     : https://prove2.me/theorems/02cd62d2-b39f-57cc-a808-87bf95f697f7
-- title:
--   Lemma prodChar_comm_apply (module Characters)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem prodChar_comm_apply {q p : ℕ} (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ p)
--       (n : ℕ) : prodChar ψ χ n = prodChar χ ψ n
--   ```
--
--   It is used in the proofs of `Young.Hybrid.isPrimitive_prodChar`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Characters`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/Characters.lean#L55-L57

import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Mathlib

open Finset
open Young
open Young.Hybrid

theorem Young.Hybrid.prodChar_comm_apply {q p : ℕ} (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ p)
    (n : ℕ) : prodChar ψ χ n = prodChar χ ψ n := by sorry
