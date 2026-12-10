-- Prove2me | Theorems.hex_48.hex_8d.Thm_ObliviousUnambiguousHierarchy_nodup_map_cons
-- name    : ObliviousUnambiguousHierarchy.nodup_map_cons
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T17:34:44.386699+00:00
-- url     : https://prove2.me/theorems/488d56af-4547-5e1d-bcf1-0cffbe561196
-- title:
--   Nodup map cons (ARR-2026-55XADDGK3Q8TES2E)
-- statement:
--   Formalized theorem `ObliviousUnambiguousHierarchy.nodup_map_cons` from **Certified Verification of Input-Oblivious Unambiguous Hierarchies** (`ARR-2026-55XADDGK3Q8TES2E`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ObliviousUnambiguousHierarchy.lean` (`ARR-2026-55XADDGK3Q8TES2E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Certified Verification of Input-Oblivious Unambiguous Hierarchies", AIRR.SCIENCE record ARR-2026-55XADDGK3Q8TES2E, https://airr.science/papers/ARR-2026-55XADDGK3Q8TES2E/ (DOI: 10.5281/zenodo.24651596) — lean/ObliviousUnambiguousHierarchy.lean#L739-L747

import Definitions.hex_1e.hex_9d.Def_ObliviousUnambiguousHierarchy_8TES2E

open ObliviousUnambiguousHierarchy

theorem ObliviousUnambiguousHierarchy.nodup_map_cons (b : Bool) : ∀ {L : List BitStr}, L.Nodup → (L.map (fun s => b :: s)).Nodup := by sorry
