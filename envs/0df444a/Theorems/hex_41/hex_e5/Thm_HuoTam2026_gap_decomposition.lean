-- Prove2me | Theorems.hex_41.hex_e5.Thm_HuoTam2026_gap_decomposition
-- name    : HuoTam2026.gap_decomposition
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T16:43:09.31011+00:00
-- url     : https://prove2.me/theorems/41e5517f-e096-5cdf-baa9-7370802ea3f3
-- title:
--   Theorem 3.2: exact decomposition Delta = J + T(W) + D (open)
-- statement:
--   Delta = J + T(W) + D, all three terms are nonnegative, J = 0 and D = 0 each iff all inputs coincide, and T(W) = 0 iff W is positive semidefinite.
-- source:
--   J. Huo and T.-Y. Tam, On the Lin-Zhang Conjecture, arXiv:2612.21393 (2026), Theorem 3.2

import Definitions.hex_5c.hex_8d.Def_HuoTam2026_Defs
import Mathlib

namespace HuoTam2026

open Matrix
open scoped ComplexOrder

theorem gap_decomposition {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (w : Fin m → ℝ) (Z : Fin m → Matrix n n ℂ) (h : WeightedFamily w Z) :
    logGap w Z = jensenGap w Z + harnackGap (wMean w Z) + detGap w Z ∧
      0 ≤ jensenGap w Z ∧ 0 ≤ harnackGap (wMean w Z) ∧ 0 ≤ detGap w Z ∧
      (jensenGap w Z = 0 ↔ ∀ i j, Z i = Z j) ∧
      (harnackGap (wMean w Z) = 0 ↔ (wMean w Z).PosSemidef) ∧
      (detGap w Z = 0 ↔ ∀ i j, Z i = Z j) := by
  sorry

end HuoTam2026
