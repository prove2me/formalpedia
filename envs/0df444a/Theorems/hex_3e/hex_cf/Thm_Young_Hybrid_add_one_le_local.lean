-- Prove2me | Theorems.hex_3e.hex_cf.Thm_Young_Hybrid_add_one_le_local
-- name    : Young.Hybrid.add_one_le_local
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:34:58.067886+00:00
-- url     : https://prove2.me/theorems/3ecf582e-94fa-5d68-8c13-f46797b0cd15
-- title:
--   Local factor bound in the divisor estimate
-- statement:
--   The local factor bound: $a + 1 \le  c_p \cdot  p^{a\varepsilon }$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Divisor`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Divisor.lean#L50-L67

import Mathlib

open Finset Real

theorem Young.Hybrid.add_one_le_local {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (a : ℝ) + 1 ≤ (if (2 : ℝ) ≤ (p : ℝ) ^ ε then 1 else 1 + 1 / (ε * log 2)) *
      ((p : ℝ) ^ a) ^ ε := by sorry
