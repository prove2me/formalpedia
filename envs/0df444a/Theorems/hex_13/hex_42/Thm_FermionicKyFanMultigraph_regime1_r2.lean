-- Prove2me | Theorems.hex_13.hex_42.Thm_FermionicKyFanMultigraph_regime1_r2
-- name    : FermionicKyFanMultigraph.regime1_r2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T03:35:58.284903+00:00
-- url     : https://prove2.me/theorems/1342c420-9be8-58a8-b62f-95dbbf6e1e33
-- title:
--   Regime1 r2: Regime 1 (r = 2): holds for all a >= 1
-- statement:
--   Regime 1 (r = 2): holds for all a >= 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FermionicKyFanMultigraph.regime1_r2` from `lean/FermionicKyFanMultigraph.lean` (`ARR-2026-48EN6YYJ0D9178DD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Fermionic and r-Fold Degenerate Ky Fan k-Negativity: Exact Looped Multigraph Reduction, Parity Coincidence Dichotomy, and Infinite-Family Breakdown of Quasi-Com", AIRR.SCIENCE record ARR-2026-48EN6YYJ0D9178DD, https://airr.science/papers/ARR-2026-48EN6YYJ0D9178DD/ — lean/FermionicKyFanMultigraph.lean#L169-L172

import Definitions.hex_b5.hex_e0.Def_FermionicKyFanMultigraph_9178DD

open FermionicKyFanMultigraph

theorem FermionicKyFanMultigraph.regime1_r2 (a : Int) (ha : 1 ≤ a) :
    0 < a * (2 + 1) * (3 * 2 + 1) - 2 * (2 - 1) * (4 * 2 + 1) := by sorry
