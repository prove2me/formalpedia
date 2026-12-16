-- Prove2me | Theorems.hex_05.hex_15.Thm_Nishibuchi2026_dirichlet_q
-- name    : Nishibuchi2026.dirichlet_q
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T22:32:12.97541+00:00
-- url     : https://prove2.me/theorems/051511b7-4457-518d-83c4-cfe1f9cf6b5e
-- title:
--   Lemma 3: for every N ≥ 1 there are infinitely many n ≥ 1 with 15Nn + 1 prime
-- statement:
--   For N ≥ 1, the set of n ≥ 1 with 15 N n + 1 prime is infinite (Dirichlet's theorem).
-- source:
--   Y. Nishibuchi, Infinitude of non-Wall-Sun-Sun primes, arXiv:2612.24870 (2026), Lemma 3

import Definitions.hex_54.hex_5f.Def_Nishibuchi2026_Defs
import Mathlib

namespace Nishibuchi2026

open Finset

theorem dirichlet_q (N : ℕ) (hN : 1 ≤ N) :
    {n : ℕ | 1 ≤ n ∧ (15 * N * n + 1).Prime}.Infinite := by
  sorry

end Nishibuchi2026
