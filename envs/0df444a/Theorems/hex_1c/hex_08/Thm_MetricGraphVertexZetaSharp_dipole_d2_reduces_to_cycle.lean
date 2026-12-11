-- Prove2me | Theorems.hex_1c.hex_08.Thm_MetricGraphVertexZetaSharp_dipole_d2_reduces_to_cycle
-- name    : MetricGraphVertexZetaSharp.dipole_d2_reduces_to_cycle
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T10:21:58.616047+00:00
-- url     : https://prove2.me/theorems/1c0879eb-3bb1-5ba3-87ea-ede5f54a73c6
-- title:
--   Dipole d2 reduces to cycle: At d = 2, the dipole formula collapses to the exact cycle dispersion identity 12*zeta_{C_{2k}}(1) = 4k^2 - 1
-- statement:
--   At d = 2, the dipole formula collapses to the exact cycle dispersion identity 12*zeta_{C_{2k}}(1) = 4k^2 - 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MetricGraphVertexZetaSharp.dipole_d2_reduces_to_cycle` from `lean/MetricGraphVertexZetaSharp.lean` (`ARR-2026-1EFAR77BXS8PK95F`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Birman-Krein Vertex Spectral Zeta Function, All-Integer Closed Forms, Catalan-Algebraic Moments, and Dipole/Star Kirchhoff Asymptotics for Metric Graphs", AIRR.SCIENCE record ARR-2026-1EFAR77BXS8PK95F, https://airr.science/papers/ARR-2026-1EFAR77BXS8PK95F/ (DOI: 10.5281/zenodo.24731789) — lean/MetricGraphVertexZetaSharp.lean#L546-L554

import Definitions.hex_bb.hex_0e.Def_MetricGraphVertexZetaSharp_8PK95F

open MetricGraphVertexZetaSharp

theorem MetricGraphVertexZetaSharp.dipole_d2_reduces_to_cycle (k : Int) :
    (8 * (k * k * k) - 2 * k) = (4 * (k * k) - 1) * (2 * k) := by sorry
