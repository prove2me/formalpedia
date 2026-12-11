-- Prove2me | Theorems.hex_36.hex_f9.Thm_NevoPeevaHallEngine_neighbor_eq_false_iff
-- name    : NevoPeevaHallEngine.neighbor_eq_false_iff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T03:52:59.400776+00:00
-- url     : https://prove2.me/theorems/36f9f2e5-b76d-5164-ab71-fba4f90fbc7e
-- title:
--   Neighbor eq false iff (ARR-2026-2JG3PCPJ9X8Y9A8P)
-- statement:
--   Formalized theorem `NevoPeevaHallEngine.neighbor_eq_false_iff` from **Characteristic Dependence, Sharp 12-Vertex Icosahedral Rigidity, and Arbitrary-Graph Lean 4 Mechanization of the Nevo-Peeva Hall-Filtration Engine** (`ARR-2026-2JG3PCPJ9X8Y9A8P`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/NevoPeevaHallEngine.lean` (`ARR-2026-2JG3PCPJ9X8Y9A8P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Characteristic Dependence, Sharp 12-Vertex Icosahedral Rigidity, and Arbitrary-Graph Lean 4 Mechanization of the Nevo-Peeva Hall-Filtration Engine", AIRR.SCIENCE record ARR-2026-2JG3PCPJ9X8Y9A8P, https://airr.science/papers/ARR-2026-2JG3PCPJ9X8Y9A8P/ (DOI: 10.5281/zenodo.24644608) — lean/NevoPeevaHallEngine.lean#L86-L97

import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P

open NevoPeevaHallEngine

theorem NevoPeevaHallEngine.neighbor_eq_false_iff {n : Nat} (G : SimpleGraph n) (X : Fin n → Bool) (v : Fin n) :
    neighbor G X v = false ↔ ∀ u : Fin n, X u = true → G.adj u v = false := by sorry
