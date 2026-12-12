-- Prove2me | Theorems.hex_1b.hex_67.Thm_AbelianRamsey_split_trailing_false
-- name    : AbelianRamsey.split_trailing_false
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:20:19.747587+00:00
-- url     : https://prove2.me/theorems/1b672fc2-ee95-5f74-91af-2b53185c4b39
-- title:
--   Split trailing false (ARR-2026-13X6JRZ7N49RGA7E)
-- statement:
--   Formalized theorem `AbelianRamsey.split_trailing_false` from **Abelian Power-Anti-Power Ramsey Thresholds: Exact Christoffel Rigidity for 1-Balanced Words, Mirror-Christoffel Words, Multi-Letter Linear Collapse, and Prime Cubic Separation** (`ARR-2026-13X6JRZ7N49RGA7E`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/AbelianRamseyCore.lean` (`ARR-2026-13X6JRZ7N49RGA7E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Abelian Power-Anti-Power Ramsey Thresholds: Exact Christoffel Rigidity for 1-Balanced Words, Mirror-Christoffel Words, Multi-Letter Linear Collapse, and Prime C", AIRR.SCIENCE record ARR-2026-13X6JRZ7N49RGA7E, https://airr.science/papers/ARR-2026-13X6JRZ7N49RGA7E/ (DOI: 10.5281/zenodo.24641744) — src/lean/AbelianRamseyCore.lean#L434-L441

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E

open AbelianRamsey

theorem AbelianRamsey.split_trailing_false (u : List Bool) (hmem : true ∈ u) :
    ∃ pre s, u = pre ++ [true] ++ List.replicate s false := by sorry
