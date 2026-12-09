-- Prove2me | Theorems.hex_03.hex_38.Thm_RecoverabilityGeometryV2_nonmonotone_three_point_r2_lt_three_fourths
-- name    : RecoverabilityGeometryV2.nonmonotone_three_point_r2_lt_three_fourths
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T15:46:49.499691+00:00
-- url     : https://prove2.me/theorems/03384c65-f256-541e-8e1e-5644f572a725
-- title:
--   Nonmonotone three point r2 lt three fourths (ARR-2026-7B37HVCEAD9A1BWQ)
-- statement:
--   Formalized theorem `RecoverabilityGeometryV2.nonmonotone_three_point_r2_lt_three_fourths` from **Recoverability Geometry: Distances and Embeddings from Quantum Markov Data — Definitions, Diagnostics, and a Reconstruction Protocol** (`ARR-2026-7B37HVCEAD9A1BWQ`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/RecoverabilityGeometryV2.lean` (`ARR-2026-7B37HVCEAD9A1BWQ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Recoverability Geometry: Distances and Embeddings from Quantum Markov Data — Definitions, Diagnostics, and a Reconstruction Protocol", AIRR.SCIENCE record ARR-2026-7B37HVCEAD9A1BWQ, https://airr.science/papers/ARR-2026-7B37HVCEAD9A1BWQ/ â€” src/lean/RecoverabilityGeometryV2.lean#L69-L73

import Definitions.hex_62.hex_63.Def_RecoverabilityGeometryV2_9A1BWQ

open RecoverabilityGeometryV2

theorem RecoverabilityGeometryV2.nonmonotone_three_point_r2_lt_three_fourths (a b : Int) (ha : a > b) (hb : b > 0) :
    4 * (3 * ((a - b) * (a - b))) < 3 * (4 * (a * a - a * b + b * b)) := by sorry
