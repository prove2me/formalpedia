-- Prove2me | Theorems.hex_1a.hex_d2.Thm_CoolingCodesOptimalBounds_T12_even_t_residual_degree_vertex_jump
-- name    : CoolingCodesOptimalBounds.T12_even_t_residual_degree_vertex_jump
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:42:40.41509+00:00
-- url     : https://prove2.me/theorems/1ad2addd-285b-5659-a164-75a84f6c69d4
-- title:
--   T12 even t residual degree vertex jump: T12: Even-t Residual-Degree Vertex Lower Bound (Theorem 3 Core!):
-- statement:
--   T12: Even-t Residual-Degree Vertex Lower Bound (Theorem 3 Core!):
--       For t = 2r (r >= 1) and any K_{w+2r}-free graph G with delta(G) >= w - 1, Property A(2r), and
--       Delta(G) <= w + r - 2, Liu et al.'s Eq. (13) yields (w - 1) * nG <= (w + r - 1) * (nG - 2r - 1),
--       which simplifies to r * nG >= (2r + 1) * (w + r - 1)!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CoolingCodesOptimalBounds.T12_even_t_residual_degree_vertex_jump` from `src/lean/CoolingCodesCert.lean` (`ARR-2026-3Z52WEEHN48QF96M`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal O(1) Closed-Form Hypergraph Bounds, Dual Gap-Closing BIBD/RBIBD Families, and Even-t Residual-Degree Refinement for (n, t, w, w-2)-Cooling Codes", AIRR.SCIENCE record ARR-2026-3Z52WEEHN48QF96M, https://airr.science/papers/ARR-2026-3Z52WEEHN48QF96M/ (DOI: 10.5281/zenodo.24641982) — src/lean/CoolingCodesCert.lean#L280-L295

import Definitions.hex_fe.hex_ce.Def_CoolingCodesCert_8QF96M

open CoolingCodesOptimalBounds

theorem CoolingCodesOptimalBounds.T12_even_t_residual_degree_vertex_jump (w r nG : Nat)
    (hw : 2 ≤ w) (hr : 1 ≤ r) (hn : 2 * r + 1 ≤ nG)
    (heq13 : (w - 1) * nG ≤ (w + r - 1) * (nG - (2 * r + 1))) :
    (2 * r + 1) * (w + r - 1) ≤ r * nG := by sorry
