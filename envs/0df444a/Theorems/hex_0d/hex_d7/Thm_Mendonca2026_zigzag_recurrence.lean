-- Prove2me | Theorems.hex_0d.hex_d7.Thm_Mendonca2026_zigzag_recurrence
-- name    : Mendonca2026.zigzag_recurrence
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T07:44:22.632731+00:00
-- url     : https://prove2.me/theorems/0dd7a553-b6fb-55c0-b556-19baf5c8ac3c
-- title:
--   The Euler recurrence 2 E_(n+1) = sum C(n,k) E_k E_(n-k) for n >= 1
-- statement:
--   For n >= 1, twice zigzag(n + 1) equals the sum over k from 0 to n of binomial(n, k) zigzag k zigzag(n - k).
-- source:
--   J. R. G. Mendonça, Euler zigzag numbers in symmetry-reduced min-plus evaluation trees, arXiv:2612.25142 (2026), Section 3, Euler recurrence

import Definitions.hex_81.hex_21.Def_Mendonca2026_Defs
import Mathlib

namespace Mendonca2026

theorem zigzag_recurrence (n : ℕ) (hn : 1 ≤ n) :
    2 * zigzag (n + 1) = ∑ k ∈ Finset.range (n + 1), n.choose k * zigzag k * zigzag (n - k) := by
  sorry

end Mendonca2026
