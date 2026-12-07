-- Prove2me | Theorems.hex_02.hex_0d.Thm_OV87_pg32_vertex_critical_witness
-- name    : OV87.pg32_vertex_critical_witness
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T18:26:36.69495+00:00
-- url     : https://prove2.me/theorems/020db161-0423-5a88-a231-5612a9596d0d
-- title:
--   6-Vertex-Criticality of $I(\mathrm{PG}(3,2))$
-- statement:
--   Removing a single vertex from $I(\mathrm{PG}(3,2))$ admits an explicit 5-vertex dominating set (`[4, 8, 12]` on points and `[0, 2]` on hyperplanes), proving by vertex-transitivity that $I(\mathrm{PG}(3,2))$ is 6-vertex-critical.\n\n**Formalization Note** Explicit witness verification (`ARR-2026-4HYGPESHWV8R8BX4`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Attaining the Universal 2Delta-1 Bondage Bound at Delta=7 via PG(3,2), All-Dimension Projective Dichotomies, Global Minimum Order n=14, and All-v>=17 Cubic Rigidity", AIRR.SCIENCE record ARR-2026-4HYGPESHWV8R8BX4 (v1), https://airr.science/papers/ARR-2026-4HYGPESHWV8R8BX4/ — lean/OV87PG32BondageAndGlobalMinOrder.lean#L135-L138

import Definitions.hex_dd.hex_68.Def_OV87

open OV87

theorem OV87.pg32_vertex_critical_witness :
    ((coverMask incMask [4, 8, 12] ||| maskBit [0, 2]) == full15) = true ∧
    (((coverMask incMask [0, 2] ||| maskBit [4, 8, 12]) &&& full15Minus0) == full15Minus0) = true := by sorry
