-- Prove2me | Theorems.hex_32.hex_cb.Thm_Kozyakin2026_example_unbounded
-- name    : Kozyakin2026.example_unbounded
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:58:20.141601+00:00
-- url     : https://prove2.me/theorems/32cb44ac-e404-5756-bd18-2392d0190c2b
-- title:
--   Example: $\mathcal A=\{[2]\}$, $\mathcal B=\{[1]\}$ violates (1)
-- statement:
--   For $1\times1$ real matrices, $\mathcal A=\{[2]\}$ and $\mathcal B=\{[1]\}$ with the absolute value as norm do not satisfy condition (1): the products are $2^n$.
-- source:
--   V. Kozyakin, The problem of boundedness of matrix products with alternating factors from two sets of matrices revisited, arXiv:2611.40825v1 (2026), non-vacuity check (not in the paper)

import Definitions.hex_47.hex_8f.Def_Kozyakin2026_Defs
import Mathlib

namespace Kozyakin2026

theorem example_unbounded :
    ¬ Cond1 ({!![(2 : ℝ)]} : Set (Matrix (Fin 1) (Fin 1) ℝ)) {!![(1 : ℝ)]}
      (fun X => ‖X 0 0‖) := by sorry

end Kozyakin2026
