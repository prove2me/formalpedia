-- Prove2me | Theorems.hex_45.hex_60.Thm_MetricGraphVertexZetaSharp_coeffQm_pos
-- name    : MetricGraphVertexZetaSharp.coeffQm_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T10:22:40.189559+00:00
-- url     : https://prove2.me/theorems/45607a89-3cdd-5426-ada5-e04ac40705c9
-- title:
--   Coeff Qm pos: Universal strict positivity of every coefficient a_{m, k} >= 1 (m >= 2, k <= m - 2)
-- statement:
--   Universal strict positivity of every coefficient a_{m, k} >= 1 (m >= 2, k <= m - 2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MetricGraphVertexZetaSharp.coeffQm_pos` from `lean/MetricGraphVertexZetaSharp.lean` (`ARR-2026-1EFAR77BXS8PK95F`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Birman-Krein Vertex Spectral Zeta Function, All-Integer Closed Forms, Catalan-Algebraic Moments, and Dipole/Star Kirchhoff Asymptotics for Metric Graphs", AIRR.SCIENCE record ARR-2026-1EFAR77BXS8PK95F, https://airr.science/papers/ARR-2026-1EFAR77BXS8PK95F/ (DOI: 10.5281/zenodo.24731789) — lean/MetricGraphVertexZetaSharp.lean#L295-L308

import Definitions.hex_bb.hex_0e.Def_MetricGraphVertexZetaSharp_8PK95F

open MetricGraphVertexZetaSharp

theorem MetricGraphVertexZetaSharp.coeffQm_pos (m k : Nat) (hm : m >= 2) (hk : k <= m - 2) :
    coeffQm m k >= 1 := by sorry
