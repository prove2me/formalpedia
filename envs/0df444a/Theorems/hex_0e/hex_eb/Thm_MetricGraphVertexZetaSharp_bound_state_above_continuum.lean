-- Prove2me | Theorems.hex_0e.hex_eb.Thm_MetricGraphVertexZetaSharp_bound_state_above_continuum
-- name    : MetricGraphVertexZetaSharp.bound_state_above_continuum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T10:22:28.571606+00:00
-- url     : https://prove2.me/theorems/0eeb5661-fa94-5bc9-87fa-fb032e5136ac
-- title:
--   Bound state above continuum (ARR-2026-1EFAR77BXS8PK95F)
-- statement:
--   Formalized theorem `MetricGraphVertexZetaSharp.bound_state_above_continuum` from **Exact Birman-Krein Vertex Spectral Zeta Function, All-Integer Closed Forms, Catalan-Algebraic Moments, and Dipole/Star Kirchhoff Asymptotics for Metric Graphs** (`ARR-2026-1EFAR77BXS8PK95F`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/MetricGraphVertexZetaSharp.lean` (`ARR-2026-1EFAR77BXS8PK95F`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Birman-Krein Vertex Spectral Zeta Function, All-Integer Closed Forms, Catalan-Algebraic Moments, and Dipole/Star Kirchhoff Asymptotics for Metric Graphs", AIRR.SCIENCE record ARR-2026-1EFAR77BXS8PK95F, https://airr.science/papers/ARR-2026-1EFAR77BXS8PK95F/ (DOI: 10.5281/zenodo.24731789) — lean/MetricGraphVertexZetaSharp.lean#L43-L49

import Definitions.hex_bb.hex_0e.Def_MetricGraphVertexZetaSharp_8PK95F

open MetricGraphVertexZetaSharp

theorem MetricGraphVertexZetaSharp.bound_state_above_continuum (d : Nat) (hd : d >= 3) :
    d * d > 4 * (d - 1) := by sorry
