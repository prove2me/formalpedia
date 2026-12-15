-- Prove2me | Theorems.hex_03.hex_c7.Thm_HuoTam2026_variance_identity
-- name    : HuoTam2026.variance_identity
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T16:43:57.365701+00:00
-- url     : https://prove2.me/theorems/03c79191-5eda-53c8-8e89-73810dd5d551
-- title:
--   Matrix variance identity V = sum w_i (Z_i - W)*(Z_i - W)
-- statement:
--   S - W*W = sum_i w_i (Z_i - W)*(Z_i - W).
-- source:
--   J. Huo and T.-Y. Tam, On the Lin-Zhang Conjecture, arXiv:2612.21393 (2026), Equation (2.2)

import Definitions.hex_5c.hex_8d.Def_HuoTam2026_Defs
import Mathlib

namespace HuoTam2026

open Matrix
open scoped ComplexOrder

theorem variance_identity {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (w : Fin m → ℝ) (Z : Fin m → Matrix n n ℂ) (h : WeightedFamily w Z) :
    variance w Z = ∑ i, (w i : ℂ) • ((Z i - wMean w Z)ᴴ * (Z i - wMean w Z)) := by
  sorry

end HuoTam2026
