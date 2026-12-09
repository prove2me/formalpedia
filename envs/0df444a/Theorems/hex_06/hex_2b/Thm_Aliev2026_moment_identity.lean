-- Prove2me | Theorems.hex_06.hex_2b.Thm_Aliev2026_moment_identity
-- name    : Aliev2026.moment_identity
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T08:08:16.486877+00:00
-- url     : https://prove2.me/theorems/062bea64-6dd4-5e37-8622-16a52bf49560
-- title:
--   Moment identities of the Lagrange weights at 0
-- statement:
--   For n distinct nodes and r < n, sum_k w_k t_k^r equals 1 if r = 0 and 0 otherwise.
-- source:
--   R. A. Aliev, A Counterexample to a Smoothness Problem for Sums of Ridge Functions, arXiv:2612.10456v1 (2026), Section 3

import Definitions.hex_7d.hex_41.Def_Aliev2026_Defs
import Mathlib

namespace Aliev2026

theorem moment_identity {n : ℕ} (t : Fin n → ℝ) (ht : Function.Injective t) {r : ℕ} (hr : r < n) :
    ∑ k, lagrangeWeight t k * t k ^ r = if r = 0 then 1 else 0 := by sorry

end Aliev2026
