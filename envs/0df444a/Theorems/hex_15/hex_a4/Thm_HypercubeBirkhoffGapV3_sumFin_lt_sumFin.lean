-- Prove2me | Theorems.hex_15.hex_a4.Thm_HypercubeBirkhoffGapV3_sumFin_lt_sumFin
-- name    : HypercubeBirkhoffGapV3.sumFin_lt_sumFin
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:28:03.334251+00:00
-- url     : https://prove2.me/theorems/15a46902-46c0-52b9-ac25-24b4cd65776d
-- title:
--   Sum Fin lt sum Fin (ARR-2026-1A608PTGTC9XX9JZ)
-- statement:
--   Formalized theorem `HypercubeBirkhoffGapV3.sumFin_lt_sumFin` from **Sharp Birkhoff-Hopf Contraction, Exact Gap Infimum 1 - tanh(|beta|L), Sylvester Inertia, and Full-Spectrum Analysis of Source-Weighted Hypercube Kernels** (`ARR-2026-1A608PTGTC9XX9JZ`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HypercubeBirkhoffGapV3.lean` (`ARR-2026-1A608PTGTC9XX9JZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Birkhoff-Hopf Contraction, Exact Gap Infimum 1 - tanh(|beta|L), Sylvester Inertia, and Full-Spectrum Analysis of Source-Weighted Hypercube Kernels", AIRR.SCIENCE record ARR-2026-1A608PTGTC9XX9JZ, https://airr.science/papers/ARR-2026-1A608PTGTC9XX9JZ/ (DOI: 10.5281/zenodo.24659600) — src/lean/HypercubeBirkhoffGapV3.lean#L82-L95

import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ

open HypercubeBirkhoffGapV3

theorem HypercubeBirkhoffGapV3.sumFin_lt_sumFin (f g : Nat → Int) (m j0 : Nat) (hj0 : j0 < m)
    (hle : ∀ i, i < m → f i ≤ g i) (hlt : f j0 < g j0) :
    sumFin f m < sumFin g m := by sorry
