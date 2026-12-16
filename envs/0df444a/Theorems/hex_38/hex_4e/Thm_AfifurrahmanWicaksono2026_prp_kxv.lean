-- Prove2me | Theorems.hex_38.hex_4e.Thm_AfifurrahmanWicaksono2026_prp_kxv
-- name    : AfifurrahmanWicaksono2026.prp_kxv
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T00:16:09.49102+00:00
-- url     : https://prove2.me/theorems/384e9c4e-011b-5a02-9c67-c12b34fb9d23
-- title:
--   Proposition 2.5: the sum of k x^2 phi(x) over k x^2 <= X
-- statement:
--   sum_{k x^2 <= X} k x^2 phi(x) = (3/(2 pi^2)) X^2 log X + eta X^2 + O(X^{5/3} (log X)^{2/3}).
-- source:
--   M. Afifurrahman and W. B. Wicaksono, Statistics of nondiagonalizable integer matrices, arXiv:2612.19925 (2026), Proposition 2.5

import Definitions.hex_ce.hex_13.Def_AfifurrahmanWicaksono2026_Defs
import Mathlib

namespace AfifurrahmanWicaksono2026

open Polynomial

theorem prp_kxv :
    ∃ C₀ : ℝ, ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      |(sumKXphi X : ℝ) - (3 / (2 * Real.pi ^ 2) * (X : ℝ) ^ 2 * Real.log X + η * (X : ℝ) ^ 2)|
          ≤ C₀ * (X : ℝ) ^ ((5 : ℝ) / 3) * Real.log X ^ ((2 : ℝ) / 3) := by
  sorry

end AfifurrahmanWicaksono2026
