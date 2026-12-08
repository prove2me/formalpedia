-- Prove2me | Theorems.hex_22.hex_6e.Thm_DelegatedMenuCore_capped_menu_monotone
-- name    : DelegatedMenuCore.capped_menu_monotone
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T07:59:43.493785+00:00
-- url     : https://prove2.me/theorems/226ed2de-4e05-51b8-92c0-73bc75943209
-- title:
--   Capped menu monotone: Theorem 2 (Universal Capped-Menu Monotonicity & Principal Domination):
-- statement:
--   Theorem 2 (Universal Capped-Menu Monotonicity & Principal Domination):
--       For ALL valuations v1 <= v2 and cap C : Int, imin v1 C <= imin v2 C, imin v1 C <= C,
--       and imin v1 C <= v1!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DelegatedMenuCore.capped_menu_monotone` from `lean/DelegatedMenuCore.lean` (`ARR-2026-5QHZQBZEGB8D6VHG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact-Rational Menu-Score, Knapsack Impossibility, and Bernstein Threshold-Guarantee Certificates for Downward-Closed Delegated Choice", AIRR.SCIENCE record ARR-2026-5QHZQBZEGB8D6VHG, https://airr.science/papers/ARR-2026-5QHZQBZEGB8D6VHG/ (DOI: 10.5281/zenodo.24648083) â€” lean/DelegatedMenuCore.lean#L75-L81

import Definitions.hex_21.hex_23.Def_DelegatedMenuCore_8D6VHG

open DelegatedMenuCore

theorem DelegatedMenuCore.capped_menu_monotone (v1 v2 C : Int) (h12 : v1 ≤ v2) :
    imin v1 C ≤ imin v2 C ∧ imin v1 C ≤ C ∧ imin v1 C ≤ v1 := by sorry
