-- Prove2me | Theorems.hex_01.hex_92.Thm_FermionicKyFanMultigraph_complete_block_budget_exact
-- name    : FermionicKyFanMultigraph.complete_block_budget_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T03:34:27.414546+00:00
-- url     : https://prove2.me/theorems/01924caa-8016-5b5c-b231-1c4fb7a73253
-- title:
--   Complete block budget exact: Cleared-denominator budget of the complete r-degenerate block C_a^{(r)}:
-- statement:
--   Cleared-denominator budget of the complete r-degenerate block C_a^{(r)}:
--       a * r * (r - 1) + r^2 * a * (a - 1) = (r * a) * (r * a - 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FermionicKyFanMultigraph.complete_block_budget_exact` from `lean/FermionicKyFanMultigraph.lean` (`ARR-2026-48EN6YYJ0D9178DD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Fermionic and r-Fold Degenerate Ky Fan k-Negativity: Exact Looped Multigraph Reduction, Parity Coincidence Dichotomy, and Infinite-Family Breakdown of Quasi-Com", AIRR.SCIENCE record ARR-2026-48EN6YYJ0D9178DD, https://airr.science/papers/ARR-2026-48EN6YYJ0D9178DD/ — lean/FermionicKyFanMultigraph.lean#L58-L62

import Definitions.hex_b5.hex_e0.Def_FermionicKyFanMultigraph_9178DD

open FermionicKyFanMultigraph

theorem FermionicKyFanMultigraph.complete_block_budget_exact (r a : Int) :
    a * r * (r - 1) + r * r * a * (a - 1) = (r * a) * (r * a - 1) := by sorry
