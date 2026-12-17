-- Prove2me | Theorems.hex_04.hex_28.Thm_Liu2026_opsys_anticlique
-- name    : Liu2026.opsys_anticlique
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T20:59:46.400932+00:00
-- url     : https://prove2.me/theorems/042849a1-0410-526f-8889-bbb53a94d2fa
-- title:
--   Corollary 2: an operator system of dimension at most n-1 has a rank-two anticlique
-- statement:
--   Every operator system V in M_n with dim_C V <= n - 1 has a rank-two projection P with P V P = C P.
-- source:
--   B. Liu, Rank-two scalar compressions and the dimension threshold for a correctable qubit, arXiv:2612.14414 (2026), Corollary 2

import Definitions.hex_54.hex_9b.Def_Liu2026_Defs
import Mathlib

namespace Liu2026

open Matrix

theorem opsys_anticlique (n : ℕ) (V : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ))
    (hV : IsOpSys V) (hd : Module.finrank ℂ V + 1 ≤ n) :
    ∃ P, IsAnticlique 2 V P := by
  sorry

end Liu2026
