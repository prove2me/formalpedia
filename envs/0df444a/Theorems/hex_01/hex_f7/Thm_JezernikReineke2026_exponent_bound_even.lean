-- Prove2me | Theorems.hex_01.hex_f7.Thm_JezernikReineke2026_exponent_bound_even
-- name    : JezernikReineke2026.exponent_bound_even
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T14:58:23.672562+00:00
-- url     : https://prove2.me/theorems/01f7ae75-e770-59ea-8743-f6a5720d959b
-- title:
--   Theorem 3.4 proof: the bound for n = 2d
-- statement:
--   For k >= 2 and integer r <= floor(eps d): E(d, d + r) with n = 2d is at most -({eps d} + (floor(eps d) - r)) (epsHat - eps) d.
-- source:
--   U. Jezernik and M. Reineke, Optimality of finite field dimension expanders, arXiv:2610.32394 (2026), Section 3.3, proof of Theorem 3.4

import Definitions.hex_9c.hex_c8.Def_JezernikReineke2026_Defs
import Mathlib

namespace JezernikReineke2026

open Module Filter Topology

theorem exponent_bound_even (k : ℕ) (hk : 2 ≤ k) (d r : ℕ) (hr : (r : ℤ) ≤ ⌊epsOpt k * d⌋) :
    Eform k (2 * d) d (d + r) ≤
      -(Int.fract (epsOpt k * d) + ((⌊epsOpt k * d⌋ : ℝ) - r)) * (epsHat k - epsOpt k) * d := by
  sorry

end JezernikReineke2026
