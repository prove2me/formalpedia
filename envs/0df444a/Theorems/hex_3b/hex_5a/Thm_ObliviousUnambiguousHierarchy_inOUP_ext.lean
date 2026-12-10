-- Prove2me | Theorems.hex_3b.hex_5a.Thm_ObliviousUnambiguousHierarchy_inOUP_ext
-- name    : ObliviousUnambiguousHierarchy.inOUP_ext
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T13:42:24.749485+00:00
-- url     : https://prove2.me/theorems/3b5a05d0-d91a-5d55-bc6f-506ea5f4e6d4
-- title:
--   In OUP ext: Helper: double negation on languages preserves `InOUP`
-- statement:
--   Helper: double negation on languages preserves `InOUP`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ObliviousUnambiguousHierarchy.inOUP_ext` from `lean/ObliviousUnambiguousHierarchy.lean` (`ARR-2026-55XADDGK3Q8TES2E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Certified Verification of Input-Oblivious Unambiguous Hierarchies", AIRR.SCIENCE record ARR-2026-55XADDGK3Q8TES2E, https://airr.science/papers/ARR-2026-55XADDGK3Q8TES2E/ (DOI: 10.5281/zenodo.24651596) — lean/ObliviousUnambiguousHierarchy.lean#L317-L323

import Definitions.hex_1e.hex_9d.Def_ObliviousUnambiguousHierarchy_8TES2E

open ObliviousUnambiguousHierarchy

theorem ObliviousUnambiguousHierarchy.inOUP_ext (B : VerifierBase) {L1 L2 : Lang} (heq : ∀ x, L1 x ↔ L2 x) (h : InOUP B L1) :
    InOUP B L2 := by sorry
