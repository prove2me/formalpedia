-- Prove2me | Theorems.hex_2d.hex_bd.Thm_HypercubeBirkhoffGapV3_int_pow_neg_sign
-- name    : HypercubeBirkhoffGapV3.int_pow_neg_sign
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:27:31.306906+00:00
-- url     : https://prove2.me/theorems/2dbdb669-7e77-5613-a816-9168ddaf6f6f
-- title:
--   Int pow neg sign (ARR-2026-1A608PTGTC9XX9JZ)
-- statement:
--   Formalized theorem `HypercubeBirkhoffGapV3.int_pow_neg_sign` from **Sharp Birkhoff-Hopf Contraction, Exact Gap Infimum 1 - tanh(|beta|L), Sylvester Inertia, and Full-Spectrum Analysis of Source-Weighted Hypercube Kernels** (`ARR-2026-1A608PTGTC9XX9JZ`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HypercubeBirkhoffGapV3.lean` (`ARR-2026-1A608PTGTC9XX9JZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Birkhoff-Hopf Contraction, Exact Gap Infimum 1 - tanh(|beta|L), Sylvester Inertia, and Full-Spectrum Analysis of Source-Weighted Hypercube Kernels", AIRR.SCIENCE record ARR-2026-1A608PTGTC9XX9JZ, https://airr.science/papers/ARR-2026-1A608PTGTC9XX9JZ/ (DOI: 10.5281/zenodo.24659600) — src/lean/HypercubeBirkhoffGapV3.lean#L1057-L1075

import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ

open HypercubeBirkhoffGapV3

theorem HypercubeBirkhoffGapV3.int_pow_neg_sign (x : Int) (hx : x < 0) (n : Nat) :
    (n % 2 = 0 → 0 < x ^ n) ∧ (n % 2 = 1 → x ^ n < 0) := by sorry
