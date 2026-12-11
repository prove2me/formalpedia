-- Prove2me | Theorems.hex_1a.hex_9a.Thm_NevoPeevaHallEngine_indepJoin_isIndep
-- name    : NevoPeevaHallEngine.indepJoin_isIndep
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T03:53:17.094227+00:00
-- url     : https://prove2.me/theorems/1a9a5998-bb87-55b5-bdee-d4e5d654f18d
-- title:
--   Indep Join is Indep (ARR-2026-2JG3PCPJ9X8Y9A8P)
-- statement:
--   Formalized theorem `NevoPeevaHallEngine.indepJoin_isIndep` from **Characteristic Dependence, Sharp 12-Vertex Icosahedral Rigidity, and Arbitrary-Graph Lean 4 Mechanization of the Nevo-Peeva Hall-Filtration Engine** (`ARR-2026-2JG3PCPJ9X8Y9A8P`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/NevoPeevaHallEngine.lean` (`ARR-2026-2JG3PCPJ9X8Y9A8P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Characteristic Dependence, Sharp 12-Vertex Icosahedral Rigidity, and Arbitrary-Graph Lean 4 Mechanization of the Nevo-Peeva Hall-Filtration Engine", AIRR.SCIENCE record ARR-2026-2JG3PCPJ9X8Y9A8P, https://airr.science/papers/ARR-2026-2JG3PCPJ9X8Y9A8P/ (DOI: 10.5281/zenodo.24644608) — lean/NevoPeevaHallEngine.lean#L363-L375

import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P

open NevoPeevaHallEngine

theorem NevoPeevaHallEngine.indepJoin_isIndep {n : Nat} (G : SimpleGraph n) (X Y : Fin n → Bool)
    (hX : IsIndep G X) (hY : IsIndep G Y) : IsIndep G (indepJoin G X Y) := by sorry
