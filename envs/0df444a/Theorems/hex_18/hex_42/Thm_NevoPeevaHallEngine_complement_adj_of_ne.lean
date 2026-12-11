-- Prove2me | Theorems.hex_18.hex_42.Thm_NevoPeevaHallEngine_complement_adj_of_ne
-- name    : NevoPeevaHallEngine.complement_adj_of_ne
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T03:51:14.920022+00:00
-- url     : https://prove2.me/theorems/1842acb7-2ba1-57a7-9507-0798c77724ea
-- title:
--   Complement adj of ne (ARR-2026-2JG3PCPJ9X8Y9A8P)
-- statement:
--   Formalized theorem `NevoPeevaHallEngine.complement_adj_of_ne` from **Characteristic Dependence, Sharp 12-Vertex Icosahedral Rigidity, and Arbitrary-Graph Lean 4 Mechanization of the Nevo-Peeva Hall-Filtration Engine** (`ARR-2026-2JG3PCPJ9X8Y9A8P`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/NevoPeevaHallEngine.lean` (`ARR-2026-2JG3PCPJ9X8Y9A8P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Characteristic Dependence, Sharp 12-Vertex Icosahedral Rigidity, and Arbitrary-Graph Lean 4 Mechanization of the Nevo-Peeva Hall-Filtration Engine", AIRR.SCIENCE record ARR-2026-2JG3PCPJ9X8Y9A8P, https://airr.science/papers/ARR-2026-2JG3PCPJ9X8Y9A8P/ (DOI: 10.5281/zenodo.24644608) — lean/NevoPeevaHallEngine.lean#L187-L191

import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P

open NevoPeevaHallEngine

theorem NevoPeevaHallEngine.complement_adj_of_ne {n : Nat} (G : SimpleGraph n) {u v : Fin n} (h : u ≠ v) :
    (complement G).adj u v = !(G.adj u v) := by sorry
