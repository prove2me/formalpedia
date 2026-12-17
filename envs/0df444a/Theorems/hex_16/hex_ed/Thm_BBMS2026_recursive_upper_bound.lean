-- Prove2me | Theorems.hex_16.hex_ed.Thm_BBMS2026_recursive_upper_bound
-- name    : BBMS2026.recursive_upper_bound
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T18:20:38.037977+00:00
-- url     : https://prove2.me/theorems/16edb75b-e234-58b5-ae83-0d4a8b121054
-- title:
--   Theorem 1 (BHMS24): P(n,d) <= P(n-k,d) C(n,k) for 1 <= k <= d < n
-- statement:
--   For 1 <= k <= d < n, P(n,d) <= P(n-k,d) C(n,k).
-- source:
--   J. Baker, S. Bereg, Z. Miller and I. H. Sudborough, On Formulas and Bounds for Chebyshev Permutation Arrays, arXiv:2612.20285 (2026), Theorem 1 (label upperbound, cited from BHMS24)

import Definitions.hex_40.hex_64.Def_BBMS2026_Defs
import Mathlib

namespace BBMS2026

open Finset

theorem recursive_upper_bound (n d k : ℕ) (hk : 1 ≤ k) (hkd : k ≤ d) (hdn : d < n) :
    P n d ≤ P (n - k) d * n.choose k := by
  sorry

end BBMS2026
