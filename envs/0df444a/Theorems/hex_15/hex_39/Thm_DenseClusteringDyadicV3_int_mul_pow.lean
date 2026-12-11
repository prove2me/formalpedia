-- Prove2me | Theorems.hex_15.hex_39.Thm_DenseClusteringDyadicV3_int_mul_pow
-- name    : DenseClusteringDyadicV3.int_mul_pow
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:46:03.274638+00:00
-- url     : https://prove2.me/theorems/15393d05-25ed-5ec0-b4de-0c5c31a70d05
-- title:
--   Int mul pow: Helper: power of product over Int
-- statement:
--   Helper: power of product over Int.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DenseClusteringDyadicV3.int_mul_pow` from `src/lean/DenseClusteringDyadicV3.lean` (`ARR-2026-31ED4MTKC18JPSDE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Elementary Dyadic Norm-Boost, Quantitative Finite-Time Spectral Gap Stability, and Sharp Counterexamples for the Dense-Family Transfer-Operator Clustering Crite", AIRR.SCIENCE record ARR-2026-31ED4MTKC18JPSDE, https://airr.science/papers/ARR-2026-31ED4MTKC18JPSDE/ (DOI: 10.5281/zenodo.24652408) — src/lean/DenseClusteringDyadicV3.lean#L129-L135

import Definitions.hex_b2.hex_f4.Def_DenseClusteringDyadicV3_8JPSDE

open DenseClusteringDyadicV3 DenseClusteringDyadicV3.Mat2

theorem DenseClusteringDyadicV3.int_mul_pow (x y : Int) (n : Nat) : (x * y) ^ n = x ^ n * y ^ n := by sorry
