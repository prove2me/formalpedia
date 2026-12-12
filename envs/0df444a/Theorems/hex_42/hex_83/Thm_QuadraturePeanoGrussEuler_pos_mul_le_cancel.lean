-- Prove2me | Theorems.hex_42.hex_83.Thm_QuadraturePeanoGrussEuler_pos_mul_le_cancel
-- name    : QuadraturePeanoGrussEuler.pos_mul_le_cancel
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T17:16:02.539899+00:00
-- url     : https://prove2.me/theorems/428345da-e3f6-5c3d-85b1-26244563c167
-- title:
--   Pos mul le cancel (ARR-2026-24GF4JK3S59Z99G8)
-- statement:
--   Formalized theorem `QuadraturePeanoGrussEuler.pos_mul_le_cancel` from **Exact Quadrature, Peano-Kernel, and Ostrowski-Gruss-Euler-Maclaurin Deficit Geometry: Six-Threshold Ostrowski-Bullen-Simpson Families, Bernstein-Certified Newton-Cotes and Hermite-Simpson Kernels, Sharp Even/Odd Discrete Popoviciu-Gruss Laws, Opposite-Sign Euler-Maclaurin Bernoulli Brackets, and Weighted Fejer-Bullen Refinement Chains** (`ARR-2026-24GF4JK3S59Z99G8`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/QuadraturePeanoGrussEuler.lean` (`ARR-2026-24GF4JK3S59Z99G8`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quadrature, Peano-Kernel, and Ostrowski-Gruss-Euler-Maclaurin Deficit Geometry: Six-Threshold Ostrowski-Bullen-Simpson Families, Bernstein-Certified Newto", AIRR.SCIENCE record ARR-2026-24GF4JK3S59Z99G8, https://airr.science/papers/ARR-2026-24GF4JK3S59Z99G8/ — src/lean/QuadraturePeanoGrussEuler.lean#L474-L479

import Definitions.hex_68.hex_b1.Def_QuadraturePeanoGrussEuler_9Z99G8

open QuadraturePeanoGrussEuler

theorem QuadraturePeanoGrussEuler.pos_mul_le_cancel (c a b : Int) (hc : 0 < c) (h : c * a ≤ c * b) : a ≤ b := by sorry
