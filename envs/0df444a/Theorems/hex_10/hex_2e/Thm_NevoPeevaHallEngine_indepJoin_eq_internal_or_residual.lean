-- Prove2me | Theorems.hex_10.hex_2e.Thm_NevoPeevaHallEngine_indepJoin_eq_internal_or_residual
-- name    : NevoPeevaHallEngine.indepJoin_eq_internal_or_residual
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T03:53:39.849785+00:00
-- url     : https://prove2.me/theorems/102e2d73-5b26-5a6d-b054-f26d96c1cf49
-- title:
--   Indep Join eq internal or residual (ARR-2026-2JG3PCPJ9X8Y9A8P)
-- statement:
--   Formalized theorem `NevoPeevaHallEngine.indepJoin_eq_internal_or_residual` from **Characteristic Dependence, Sharp 12-Vertex Icosahedral Rigidity, and Arbitrary-Graph Lean 4 Mechanization of the Nevo-Peeva Hall-Filtration Engine** (`ARR-2026-2JG3PCPJ9X8Y9A8P`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/NevoPeevaHallEngine.lean` (`ARR-2026-2JG3PCPJ9X8Y9A8P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Characteristic Dependence, Sharp 12-Vertex Icosahedral Rigidity, and Arbitrary-Graph Lean 4 Mechanization of the Nevo-Peeva Hall-Filtration Engine", AIRR.SCIENCE record ARR-2026-2JG3PCPJ9X8Y9A8P, https://airr.science/papers/ARR-2026-2JG3PCPJ9X8Y9A8P/ (DOI: 10.5281/zenodo.24644608) — lean/NevoPeevaHallEngine.lean#L521-L530

import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P

open NevoPeevaHallEngine

theorem NevoPeevaHallEngine.indepJoin_eq_internal_or_residual {n : Nat} (G : SimpleGraph n)
    (z W : Fin n → Bool) (hW : IsIndep G W) (v : Fin n) :
    indepJoin G z W v = (internalComplement G z W v || residualPart G z W v) := by sorry
