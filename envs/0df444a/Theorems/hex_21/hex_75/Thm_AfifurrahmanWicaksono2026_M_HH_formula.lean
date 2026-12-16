-- Prove2me | Theorems.hex_21.hex_75.Thm_AfifurrahmanWicaksono2026_M_HH_formula
-- name    : AfifurrahmanWicaksono2026.M_HH_formula
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T00:19:20.260242+00:00
-- url     : https://prove2.me/theorems/2175cea4-18a5-5141-8b00-a5c83a564d54
-- title:
--   Exact formula for M(H, H)
-- statement:
--   M(H, H) = 2 sum_{1 <= m <= sqrt(H)} phi(m) floor(H/m^2) - H. The paper states this up to O(1) (eqn:nmsmall with a = 0); it is exact.
-- source:
--   M. Afifurrahman and W. B. Wicaksono, Statistics of nondiagonalizable integer matrices, arXiv:2612.19925 (2026), Section 3, eqn:nmsmall

import Definitions.hex_ce.hex_13.Def_AfifurrahmanWicaksono2026_Defs
import Mathlib

namespace AfifurrahmanWicaksono2026

open Polynomial

theorem M_HH_formula (H : ℕ) :
    (M H H : ℤ) = 2 * ∑ m ∈ Finset.Icc 1 (Nat.sqrt H), (Nat.totient m * (H / m ^ 2) : ℕ) - H := by
  sorry

end AfifurrahmanWicaksono2026
