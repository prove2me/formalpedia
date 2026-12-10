-- Prove2me | Theorems.hex_3d.hex_77.Thm_ObliviousUnambiguousHierarchy_allBitStrs_mem_len
-- name    : ObliviousUnambiguousHierarchy.allBitStrs_mem_len
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T17:34:19.874858+00:00
-- url     : https://prove2.me/theorems/3d770613-0967-5e05-aa02-a4fbcababf71
-- title:
--   All Bit Strs mem len (ARR-2026-55XADDGK3Q8TES2E)
-- statement:
--   Formalized theorem `ObliviousUnambiguousHierarchy.allBitStrs_mem_len` from **Certified Verification of Input-Oblivious Unambiguous Hierarchies** (`ARR-2026-55XADDGK3Q8TES2E`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ObliviousUnambiguousHierarchy.lean` (`ARR-2026-55XADDGK3Q8TES2E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Certified Verification of Input-Oblivious Unambiguous Hierarchies", AIRR.SCIENCE record ARR-2026-55XADDGK3Q8TES2E, https://airr.science/papers/ARR-2026-55XADDGK3Q8TES2E/ (DOI: 10.5281/zenodo.24651596) — lean/ObliviousUnambiguousHierarchy.lean#L730-L736

import Definitions.hex_1e.hex_9d.Def_ObliviousUnambiguousHierarchy_8TES2E

open ObliviousUnambiguousHierarchy

theorem ObliviousUnambiguousHierarchy.allBitStrs_mem_len : ∀ (n : Nat) (s : BitStr), s ∈ allBitStrs n → s.length = n := by sorry
