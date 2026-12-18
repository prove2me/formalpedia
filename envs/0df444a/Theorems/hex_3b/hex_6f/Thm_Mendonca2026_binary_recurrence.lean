-- Prove2me | Theorems.hex_3b.hex_6f.Thm_Mendonca2026_binary_recurrence
-- name    : Mendonca2026.binary_recurrence
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T06:51:04.272772+00:00
-- url     : https://prove2.me/theorems/3b6f373d-634f-5cee-a043-fabed057a1db
-- title:
--   Lemma 1: the binary recurrence for A_N^(2)(j)
-- statement:
--   For 1 <= j < 2^N, A 2 (N + 1) j = A 2 N j + sum over 1 <= a < j - a of A 2 N a times A 2 N (j - a), plus binomial(A 2 N (j/2) + 1, 2) when j is even.
-- source:
--   J. R. G. Mendonça, Euler zigzag numbers in symmetry-reduced min-plus evaluation trees, arXiv:2612.25142 (2026), Lemma 1

import Definitions.hex_81.hex_21.Def_Mendonca2026_Defs
import Mathlib

namespace Mendonca2026

theorem binary_recurrence (N j : ℕ) (hj : 1 ≤ j) (hjN : j < 2 ^ N) :
    A 2 (N + 1) j = A 2 N j +
      (∑ a ∈ (Finset.range j).filter (fun a => 1 ≤ a ∧ a < j - a), A 2 N a * A 2 N (j - a)) +
      (if 2 ∣ j then (A 2 N (j / 2) + 1).choose 2 else 0) := by
  sorry

end Mendonca2026
