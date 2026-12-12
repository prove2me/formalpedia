-- Prove2me | Theorems.hex_42.hex_39.Thm_QuadraturePeanoGrussEuler_chebyshev_inner
-- name    : QuadraturePeanoGrussEuler.chebyshev_inner
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T17:16:17.167116+00:00
-- url     : https://prove2.me/theorems/4239cfab-912e-5c86-a77d-f1d7ae92c366
-- title:
--   Chebyshev inner (ARR-2026-24GF4JK3S59Z99G8)
-- statement:
--   Formalized theorem `QuadraturePeanoGrussEuler.chebyshev_inner` from **Exact Quadrature, Peano-Kernel, and Ostrowski-Gruss-Euler-Maclaurin Deficit Geometry: Six-Threshold Ostrowski-Bullen-Simpson Families, Bernstein-Certified Newton-Cotes and Hermite-Simpson Kernels, Sharp Even/Odd Discrete Popoviciu-Gruss Laws, Opposite-Sign Euler-Maclaurin Bernoulli Brackets, and Weighted Fejer-Bullen Refinement Chains** (`ARR-2026-24GF4JK3S59Z99G8`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/QuadraturePeanoGrussEuler.lean` (`ARR-2026-24GF4JK3S59Z99G8`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quadrature, Peano-Kernel, and Ostrowski-Gruss-Euler-Maclaurin Deficit Geometry: Six-Threshold Ostrowski-Bullen-Simpson Families, Bernstein-Certified Newto", AIRR.SCIENCE record ARR-2026-24GF4JK3S59Z99G8, https://airr.science/papers/ARR-2026-24GF4JK3S59Z99G8/ — src/lean/QuadraturePeanoGrussEuler.lean#L756-L766

import Definitions.hex_68.hex_b1.Def_QuadraturePeanoGrussEuler_9Z99G8

open QuadraturePeanoGrussEuler

theorem QuadraturePeanoGrussEuler.chebyshev_inner (x y : Nat → Int) (a b : Int) :
    ∀ n : Nat,
      sum1 (fun i => (x i - a) * (y i - b)) n
        = sum1 (fun i => x i * y i) n - b * sum1 x n - a * sum1 y n + (n : Int) * a * b := by sorry
