-- Prove2me | Theorems.hex_2a.hex_9e.Thm_FermionicKyFanMultigraph_thm3_case_B1_identity
-- name    : FermionicKyFanMultigraph.thm3_case_B1_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T03:34:39.637541+00:00
-- url     : https://prove2.me/theorems/2a9ede08-41da-57b7-a962-9884ce3a8804
-- title:
--   Thm3 case B1 identity: Case B1 exact identity modulo S^2 = L^2 + t^2:
-- statement:
--   Case B1 exact identity modulo S^2 = L^2 + t^2:
--       (S - L)*(L + S - 2*d) - (t - d)^2 = (S^2 - L^2 - t^2) + d*(2*L + 2*t - d - 2*S).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FermionicKyFanMultigraph.thm3_case_B1_identity` from `lean/FermionicKyFanMultigraph.lean` (`ARR-2026-48EN6YYJ0D9178DD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Fermionic and r-Fold Degenerate Ky Fan k-Negativity: Exact Looped Multigraph Reduction, Parity Coincidence Dichotomy, and Infinite-Family Breakdown of Quasi-Com", AIRR.SCIENCE record ARR-2026-48EN6YYJ0D9178DD, https://airr.science/papers/ARR-2026-48EN6YYJ0D9178DD/ — lean/FermionicKyFanMultigraph.lean#L66-L71

import Definitions.hex_b5.hex_e0.Def_FermionicKyFanMultigraph_9178DD

open FermionicKyFanMultigraph

theorem FermionicKyFanMultigraph.thm3_case_B1_identity (L t d S : Int) :
    (S - L) * (L + S - 2 * d) - (t - d) * (t - d)
      = (S * S - L * L - t * t) + d * (2 * L + 2 * t - d - 2 * S) := by sorry
