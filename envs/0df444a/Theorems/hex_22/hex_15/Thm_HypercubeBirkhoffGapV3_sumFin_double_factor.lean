-- Prove2me | Theorems.hex_22.hex_15.Thm_HypercubeBirkhoffGapV3_sumFin_double_factor
-- name    : HypercubeBirkhoffGapV3.sumFin_double_factor
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:28:11.497291+00:00
-- url     : https://prove2.me/theorems/22158219-cb93-5475-bda2-0ba0d4702fc9
-- title:
--   Sum Fin double factor (ARR-2026-1A608PTGTC9XX9JZ)
-- statement:
--   Formalized theorem `HypercubeBirkhoffGapV3.sumFin_double_factor` from **Sharp Birkhoff-Hopf Contraction, Exact Gap Infimum 1 - tanh(|beta|L), Sylvester Inertia, and Full-Spectrum Analysis of Source-Weighted Hypercube Kernels** (`ARR-2026-1A608PTGTC9XX9JZ`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HypercubeBirkhoffGapV3.lean` (`ARR-2026-1A608PTGTC9XX9JZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Birkhoff-Hopf Contraction, Exact Gap Infimum 1 - tanh(|beta|L), Sylvester Inertia, and Full-Spectrum Analysis of Source-Weighted Hypercube Kernels", AIRR.SCIENCE record ARR-2026-1A608PTGTC9XX9JZ, https://airr.science/papers/ARR-2026-1A608PTGTC9XX9JZ/ (DOI: 10.5281/zenodo.24659600) — src/lean/HypercubeBirkhoffGapV3.lean#L97-L114

import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ

open HypercubeBirkhoffGapV3

theorem HypercubeBirkhoffGapV3.sumFin_double_factor (f g : Nat → Int) (m : Nat) :
    sumFin (fun i => sumFin (fun j => f i * g j) m) m = sumFin f m * sumFin g m := by sorry
