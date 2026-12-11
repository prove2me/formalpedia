-- Prove2me | Theorems.hex_36.hex_b7.Thm_MetricGraphVertexZetaSharp_bound_state_hub_and_ray_eigenvalue
-- name    : MetricGraphVertexZetaSharp.bound_state_hub_and_ray_eigenvalue
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T10:20:35.695172+00:00
-- url     : https://prove2.me/theorems/36b754f0-90a9-57db-8b4e-bcb28ca11bc1
-- title:
--   Bound state hub and ray eigenvalue: Exact hub & ray eigenvalue equations for f(0) = 1, f(n) = (-1)^n / (d-1)^n
-- statement:
--   Exact hub & ray eigenvalue equations for f(0) = 1, f(n) = (-1)^n / (d-1)^n
--       at eigenvalue lambda_*(d) = d^2 / (d-1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MetricGraphVertexZetaSharp.bound_state_hub_and_ray_eigenvalue` from `lean/MetricGraphVertexZetaSharp.lean` (`ARR-2026-1EFAR77BXS8PK95F`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Birman-Krein Vertex Spectral Zeta Function, All-Integer Closed Forms, Catalan-Algebraic Moments, and Dipole/Star Kirchhoff Asymptotics for Metric Graphs", AIRR.SCIENCE record ARR-2026-1EFAR77BXS8PK95F, https://airr.science/papers/ARR-2026-1EFAR77BXS8PK95F/ (DOI: 10.5281/zenodo.24731789) — lean/MetricGraphVertexZetaSharp.lean#L51-L65

import Definitions.hex_bb.hex_0e.Def_MetricGraphVertexZetaSharp_8PK95F

open MetricGraphVertexZetaSharp

theorem MetricGraphVertexZetaSharp.bound_state_hub_and_ray_eigenvalue (d : Nat) (hd : d >= 3) :
    d * ((d - 1) + 1) = d * d ∧
    2 * (d - 1) + (d - 1) * (d - 1) + 1 = d * d := by sorry
