-- Prove2me | Theorems.hex_20.hex_a0.Thm_Liu2026_tdown_eq
-- name    : Liu2026.tdown_eq
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T21:01:28.121362+00:00
-- url     : https://prove2.me/theorems/20a003d3-2176-58df-9500-d63678119cca
-- title:
--   T_down(n,1) = n for n >= 1 (the k = 1 case of Weaver's conjecture)
-- statement:
--   For n >= 1 the least dimension of an operator system in M_n without a 2-anticlique is n.
-- source:
--   B. Liu, Rank-two scalar compressions and the dimension threshold for a correctable qubit, arXiv:2612.14414 (2026), Quantum graphs paragraph

import Definitions.hex_54.hex_9b.Def_Liu2026_Defs
import Mathlib

namespace Liu2026

open Matrix

theorem tdown_eq (n : ℕ) (hn : 1 ≤ n) : Tdown n 1 = n := by
  sorry

end Liu2026
