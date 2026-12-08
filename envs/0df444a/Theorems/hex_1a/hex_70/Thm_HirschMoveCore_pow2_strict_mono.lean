-- Prove2me | Theorems.hex_1a.hex_70.Thm_HirschMoveCore_pow2_strict_mono
-- name    : HirschMoveCore.pow2_strict_mono
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T06:20:07.858735+00:00
-- url     : https://prove2.me/theorems/1a70245b-bd60-5f72-939c-b03766ea85f0
-- title:
--   Pow2 strict mono (ARR-2026-5T648K7WRG9EYT22)
-- statement:
--   Formalized theorem `HirschMoveCore.pow2_strict_mono` from **Exact-Q Polytope-Diameter Certificates, Projective Doubly-Stochastic Packing Isomorphisms, and Machine-Checked s-Move Lower Bounds for the Disproof of the Polynomial Hirsch Conjecture** (`ARR-2026-5T648K7WRG9EYT22`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/HirschMoveCore.lean` (`ARR-2026-5T648K7WRG9EYT22`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact-Q Polytope-Diameter Certificates, Projective Doubly-Stochastic Packing Isomorphisms, and Machine-Checked s-Move Lower Bounds for the Disproof of the Polyn", AIRR.SCIENCE record ARR-2026-5T648K7WRG9EYT22, https://airr.science/papers/ARR-2026-5T648K7WRG9EYT22/ (DOI: 10.5281/zenodo.24645606) â€” lean/HirschMoveCore.lean#L58-L67

import Definitions.hex_3d.hex_8a.Def_HirschMoveCore_9EYT22

open HirschMoveCore

theorem HirschMoveCore.pow2_strict_mono {a b : Nat} (h : a < b) : pow2 a < pow2 b := by sorry
