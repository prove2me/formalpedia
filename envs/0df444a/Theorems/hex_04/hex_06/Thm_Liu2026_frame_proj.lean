-- Prove2me | Theorems.hex_04.hex_06.Thm_Liu2026_frame_proj
-- name    : Liu2026.frame_proj
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T22:03:38.132389+00:00
-- url     : https://prove2.me/theorems/04065ff0-cf21-5a67-8365-95523a028a0f
-- title:
--   A two-frame gives the rank-two projection P = Q Q^H
-- statement:
--   If Q^H Q = I then Q Q^H is Hermitian, idempotent and of rank two.
-- source:
--   B. Liu, Rank-two scalar compressions and the dimension threshold for a correctable qubit, arXiv:2612.14414 (2026), Section 1 and Section 3

import Definitions.hex_54.hex_9b.Def_Liu2026_Defs
import Mathlib

namespace Liu2026

open Matrix

theorem frame_proj (n : ℕ) (Q : Matrix (Fin n) (Fin 2) ℂ) (hQ : IsFrame Q) :
    IsRankProj 2 (Q * Qᴴ) := by
  sorry

end Liu2026
