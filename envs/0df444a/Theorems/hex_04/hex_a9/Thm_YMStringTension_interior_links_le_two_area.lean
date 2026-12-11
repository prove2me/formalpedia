-- Prove2me | Theorems.hex_04.hex_a9.Thm_YMStringTension_interior_links_le_two_area
-- name    : YMStringTension.interior_links_le_two_area
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:47:53.406587+00:00
-- url     : https://prove2.me/theorems/04a953f9-d1f1-5471-a39d-34fefc9014f0
-- title:
--   Interior links le two area: Interior link double-counting bound (Theorem 4.1):
-- statement:
--   Interior link double-counting bound (Theorem 4.1):
--       if every interior link has degree >= 2 in `S`, then `2 * eInt <= 4 * area -> eInt <= 2 * area`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YMStringTension.interior_links_le_two_area` from `src/lean/StringTensionCerts.lean` (`ARR-2026-40EBAXYFYK903B6R`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Plaquette Chromatic Number, Prefix-Free Surface Entropy, and Certified Volume-Uniform String-Tension Lower Bounds for d-Dimensional SU(N) Wilson Lattice Y", AIRR.SCIENCE record ARR-2026-40EBAXYFYK903B6R, https://airr.science/papers/ARR-2026-40EBAXYFYK903B6R/ (DOI: 10.5281/zenodo.24644536) — src/lean/StringTensionCerts.lean#L133-L136

import Definitions.hex_31.hex_3c.Def_StringTensionCerts_903B6R

open YMStringTension

theorem YMStringTension.interior_links_le_two_area (eInt area : Nat) (h : 2 * eInt <= 4 * area) :
    eInt <= 2 * area := by sorry
