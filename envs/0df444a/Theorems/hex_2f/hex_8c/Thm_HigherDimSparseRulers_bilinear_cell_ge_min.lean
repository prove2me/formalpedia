-- Prove2me | Theorems.hex_2f.hex_8c.Thm_HigherDimSparseRulers_bilinear_cell_ge_min
-- name    : HigherDimSparseRulers.bilinear_cell_ge_min
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T16:36:11.348843+00:00
-- url     : https://prove2.me/theorems/2f8c0f19-81f8-56b8-9cce-a79670a41e3b
-- title:
--   Bilinear cell ge min: On `[0, 1]^2`, any bilinear interpolation of four corner values
-- statement:
--   On `[0, 1]^2`, any bilinear interpolation of four corner values
--   `a00, a10, a01, a11 ≥ M` is `≥ M` at every rational point `(p1/q, p2/q)`.
--   Multiplying through by `q^2` gives an exact integer inequality with zero floats.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HigherDimSparseRulers.bilinear_cell_ge_min` from `src/lean/HigherDimSparseRulers.lean` (`ARR-2026-4XQ0BJWKA39NQRY9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Higher-Dimensional Restricted Sparse Rulers: Exact Asymptotic Scaling, Strict Non-Tensorizability, Spectral Barriers, and Unrestricted Difference Bases", AIRR.SCIENCE record ARR-2026-4XQ0BJWKA39NQRY9, https://airr.science/papers/ARR-2026-4XQ0BJWKA39NQRY9/ — src/lean/HigherDimSparseRulers.lean#L14-L45

import Definitions.hex_ac.hex_59.Def_HigherDimSparseRulers_9NQRY9

set_option maxRecDepth 200000
set_option maxHeartbeats 800000
open HigherDimSparseRulers

theorem HigherDimSparseRulers.bilinear_cell_ge_min
    (q p1 p2 : Nat) (hp1 : p1 ≤ q) (hp2 : p2 ≤ q)
    (a00 a10 a01 a11 M : Nat)
    (h00 : M ≤ a00) (h10 : M ≤ a10) (h01 : M ≤ a01) (h11 : M ≤ a11) :
    q * q * M ≤
      (q - p1) * (q - p2) * a00 +
      p1 * (q - p2) * a10 +
      (q - p1) * p2 * a01 +
      p1 * p2 * a11 := by sorry
