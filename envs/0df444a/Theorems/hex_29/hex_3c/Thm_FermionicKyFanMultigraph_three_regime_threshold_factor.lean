-- Prove2me | Theorems.hex_29.hex_3c.Thm_FermionicKyFanMultigraph_three_regime_threshold_factor
-- name    : FermionicKyFanMultigraph.three_regime_threshold_factor
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T03:35:52.088979+00:00
-- url     : https://prove2.me/theorems/293cb2f1-ecb2-5710-8e60-d10a6652ec81
-- title:
--   Three regime threshold factor: Exact three-regime threshold factor:
-- statement:
--   Exact three-regime threshold factor:
--       3*a*r^2 + 4*a*r + a - 8*r^2 + 6*r + 2 = a*(r + 1)*(3*r + 1) - 2*(r - 1)*(4*r + 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FermionicKyFanMultigraph.three_regime_threshold_factor` from `lean/FermionicKyFanMultigraph.lean` (`ARR-2026-48EN6YYJ0D9178DD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Fermionic and r-Fold Degenerate Ky Fan k-Negativity: Exact Looped Multigraph Reduction, Parity Coincidence Dichotomy, and Infinite-Family Breakdown of Quasi-Com", AIRR.SCIENCE record ARR-2026-48EN6YYJ0D9178DD, https://airr.science/papers/ARR-2026-48EN6YYJ0D9178DD/ — lean/FermionicKyFanMultigraph.lean#L162-L167

import Definitions.hex_b5.hex_e0.Def_FermionicKyFanMultigraph_9178DD

open FermionicKyFanMultigraph

theorem FermionicKyFanMultigraph.three_regime_threshold_factor (r a : Int) :
    3 * a * r * r + 4 * a * r + a - 8 * r * r + 6 * r + 2
    = a * (r + 1) * (3 * r + 1) - 2 * (r - 1) * (4 * r + 1) := by sorry
