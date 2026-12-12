-- Prove2me | Theorems.hex_47.hex_3a.Thm_HypercubeBirkhoffGapV3_sumFin_sub
-- name    : HypercubeBirkhoffGapV3.sumFin_sub
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:26:03.768362+00:00
-- url     : https://prove2.me/theorems/473ad147-b317-5710-99c8-0c4713a521ea
-- title:
--   Sum Fin sub (ARR-2026-1A608PTGTC9XX9JZ)
-- statement:
--   Formalized theorem `HypercubeBirkhoffGapV3.sumFin_sub` from **Sharp Birkhoff-Hopf Contraction, Exact Gap Infimum 1 - tanh(|beta|L), Sylvester Inertia, and Full-Spectrum Analysis of Source-Weighted Hypercube Kernels** (`ARR-2026-1A608PTGTC9XX9JZ`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HypercubeBirkhoffGapV3.lean` (`ARR-2026-1A608PTGTC9XX9JZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Birkhoff-Hopf Contraction, Exact Gap Infimum 1 - tanh(|beta|L), Sylvester Inertia, and Full-Spectrum Analysis of Source-Weighted Hypercube Kernels", AIRR.SCIENCE record ARR-2026-1A608PTGTC9XX9JZ, https://airr.science/papers/ARR-2026-1A608PTGTC9XX9JZ/ (DOI: 10.5281/zenodo.24659600) — src/lean/HypercubeBirkhoffGapV3.lean#L50-L54

import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ

open HypercubeBirkhoffGapV3

theorem HypercubeBirkhoffGapV3.sumFin_sub (f g : Nat → Int) (m : Nat) :
    sumFin (fun i => f i - g i) m = sumFin f m - sumFin g m := by sorry
