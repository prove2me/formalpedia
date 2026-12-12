-- Prove2me | Theorems.hex_35.hex_e1.Thm_QuadraturePeanoGrussEuler_discrete_convex_hermite_hadamard_bullen_chain
-- name    : QuadraturePeanoGrussEuler.discrete_convex_hermite_hadamard_bullen_chain
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T17:18:31.887135+00:00
-- url     : https://prove2.me/theorems/35e1adcc-a0da-52e4-abde-a2468739a6c9
-- title:
--   Discrete convex hermite hadamard bullen chain: **Theorem 26** (`discrete_convex_hermite_hadamard_bullen_chain`):
-- statement:
--   **Theorem 26** (`discrete_convex_hermite_hadamard_bullen_chain`):
--       Full structural induction for ALL `n ≥ 1` and ALL discrete convex sequences `f : Nat → Int`
--       (`∀ k, f(k+2) - 2 f(k+1) + f(k) ≥ 0`), proving the complete discrete Hermite-Hadamard-Bullen
--       refinement chain:
--       `4 * n * f(n) ≤ discTrap f n ≤ n * (f(0) + 2 f(n) + f(2n)) ≤ 2 * n * (f(0) + f(2n))`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuadraturePeanoGrussEuler.discrete_convex_hermite_hadamard_bullen_chain` from `src/lean/QuadraturePeanoGrussEuler.lean` (`ARR-2026-24GF4JK3S59Z99G8`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quadrature, Peano-Kernel, and Ostrowski-Gruss-Euler-Maclaurin Deficit Geometry: Six-Threshold Ostrowski-Bullen-Simpson Families, Bernstein-Certified Newto", AIRR.SCIENCE record ARR-2026-24GF4JK3S59Z99G8, https://airr.science/papers/ARR-2026-24GF4JK3S59Z99G8/ — src/lean/QuadraturePeanoGrussEuler.lean#L1206-L1302

import Definitions.hex_68.hex_b1.Def_QuadraturePeanoGrussEuler_9Z99G8

open QuadraturePeanoGrussEuler

theorem QuadraturePeanoGrussEuler.discrete_convex_hermite_hadamard_bullen_chain (f : Nat → Int) (n : Nat) (hn : 1 ≤ n)
    (hconv : ∀ k : Nat, 0 ≤ f (k + 2) - 2 * f (k + 1) + f k) :
    4 * (n : Int) * f n ≤ discTrap f n ∧
    discTrap f n ≤ (n : Int) * (f 0 + 2 * f n + f (2 * n)) ∧
    (n : Int) * (f 0 + 2 * f n + f (2 * n)) ≤ 2 * (n : Int) * (f 0 + f (2 * n)) := by sorry
