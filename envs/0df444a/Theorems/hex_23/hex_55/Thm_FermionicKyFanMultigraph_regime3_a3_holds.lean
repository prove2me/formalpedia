-- Prove2me | Theorems.hex_23.hex_55.Thm_FermionicKyFanMultigraph_regime3_a3_holds
-- name    : FermionicKyFanMultigraph.regime3_a3_holds
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T03:36:57.250789+00:00
-- url     : https://prove2.me/theorems/235529fa-a6a1-5059-a0dd-b920b82b8390
-- title:
--   Regime3 a3 holds (ARR-2026-48EN6YYJ0D9178DD)
-- statement:
--   Formalized theorem `FermionicKyFanMultigraph.regime3_a3_holds` from **Fermionic and r-Fold Degenerate Ky Fan k-Negativity: Exact Looped Multigraph Reduction, Parity Coincidence Dichotomy, and Infinite-Family Breakdown of Quasi-Complete Optimality** (`ARR-2026-48EN6YYJ0D9178DD`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/FermionicKyFanMultigraph.lean` (`ARR-2026-48EN6YYJ0D9178DD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Fermionic and r-Fold Degenerate Ky Fan k-Negativity: Exact Looped Multigraph Reduction, Parity Coincidence Dichotomy, and Infinite-Family Breakdown of Quasi-Com", AIRR.SCIENCE record ARR-2026-48EN6YYJ0D9178DD, https://airr.science/papers/ARR-2026-48EN6YYJ0D9178DD/ — lean/FermionicKyFanMultigraph.lean#L200-L206

import Definitions.hex_b5.hex_e0.Def_FermionicKyFanMultigraph_9178DD

open FermionicKyFanMultigraph

theorem FermionicKyFanMultigraph.regime3_a3_holds (r : Int) (hr : 2 ≤ r) :
    0 < 3 * (r + 1) * (3 * r + 1) - 2 * (r - 1) * (4 * r + 1) := by sorry
