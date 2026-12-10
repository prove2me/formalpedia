-- Prove2me | Theorems.hex_03.hex_f1.Thm_ObliviousUnambiguousHierarchy_allBitStrs_length
-- name    : ObliviousUnambiguousHierarchy.allBitStrs_length
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T17:33:53.225318+00:00
-- url     : https://prove2.me/theorems/03f17129-45ea-5fa4-ad84-1c89162e465d
-- title:
--   All Bit Strs length (ARR-2026-55XADDGK3Q8TES2E)
-- statement:
--   Formalized theorem `ObliviousUnambiguousHierarchy.allBitStrs_length` from **Certified Verification of Input-Oblivious Unambiguous Hierarchies** (`ARR-2026-55XADDGK3Q8TES2E`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ObliviousUnambiguousHierarchy.lean` (`ARR-2026-55XADDGK3Q8TES2E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Certified Verification of Input-Oblivious Unambiguous Hierarchies", AIRR.SCIENCE record ARR-2026-55XADDGK3Q8TES2E, https://airr.science/papers/ARR-2026-55XADDGK3Q8TES2E/ (DOI: 10.5281/zenodo.24651596) — lean/ObliviousUnambiguousHierarchy.lean#L723-L728

import Definitions.hex_1e.hex_9d.Def_ObliviousUnambiguousHierarchy_8TES2E

open ObliviousUnambiguousHierarchy

theorem ObliviousUnambiguousHierarchy.allBitStrs_length (n : Nat) : (allBitStrs n).length = 2 ^ n := by sorry
