-- Prove2me | Theorems.hex_11.hex_0c.Thm_ObliviousUnambiguousHierarchy_slotCount_strict_mono
-- name    : ObliviousUnambiguousHierarchy.slotCount_strict_mono
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T17:32:00.282436+00:00
-- url     : https://prove2.me/theorems/110ce3bb-fa1a-5c6b-8a73-9b2dda4c6758
-- title:
--   Slot Count strict mono: If `s1 ⊆ s2` pointwise and `∃ k, s1 k = false ∧ s2 k = true`, then `slotCount N s1 < slotCount N s2`
-- statement:
--   If `s1 ⊆ s2` pointwise and `∃ k, s1 k = false ∧ s2 k = true`, then `slotCount N s1 < slotCount N s2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ObliviousUnambiguousHierarchy.slotCount_strict_mono` from `lean/ObliviousUnambiguousHierarchy.lean` (`ARR-2026-55XADDGK3Q8TES2E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Certified Verification of Input-Oblivious Unambiguous Hierarchies", AIRR.SCIENCE record ARR-2026-55XADDGK3Q8TES2E, https://airr.science/papers/ARR-2026-55XADDGK3Q8TES2E/ (DOI: 10.5281/zenodo.24651596) — lean/ObliviousUnambiguousHierarchy.lean#L534-L572

import Definitions.hex_1e.hex_9d.Def_ObliviousUnambiguousHierarchy_8TES2E

open ObliviousUnambiguousHierarchy

theorem ObliviousUnambiguousHierarchy.slotCount_strict_mono : ∀ {N : Nat} {s1 s2 : Fin N → Bool},
    (∀ i, s1 i = true → s2 i = true) →
    (∃ k, s1 k = false ∧ s2 k = true) →
    slotCount N s1 < slotCount N s2 := by sorry
