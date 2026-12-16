-- Prove2me | Theorems.hex_34.hex_a8.Thm_Gambini2026_stirling_sub_one
-- name    : Gambini2026.stirling_sub_one
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T02:26:58.881463+00:00
-- url     : https://prove2.me/theorems/34a8dd8c-34e2-5f69-a3e5-7af53243dd8e
-- title:
--   s(N, N - 1) = C(N, 2)
-- statement:
--   For N >= 1, the Stirling number s(N, N - 1) equals the binomial coefficient C(N, 2).
-- source:
--   A. Gambini, Counterexamples to valuation formulas for Stirling numbers of the first kind, arXiv:2612.21939 (2026), Section 1

import Definitions.hex_de.hex_ec.Def_Gambini2026_Defs
import Mathlib

namespace Gambini2026

theorem stirling_sub_one (N : ℕ) (hN : 1 ≤ N) :
    Nat.stirlingFirst N (N - 1) = N.choose 2 := by
  sorry

end Gambini2026
