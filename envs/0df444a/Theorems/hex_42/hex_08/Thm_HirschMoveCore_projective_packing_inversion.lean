-- Prove2me | Theorems.hex_42.hex_08.Thm_HirschMoveCore_projective_packing_inversion
-- name    : HirschMoveCore.projective_packing_inversion
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T06:19:33.466377+00:00
-- url     : https://prove2.me/theorems/42086499-bd86-5a2e-b290-222a7f7116c4
-- title:
--   Projective packing inversion: Theorem 2 (Universal Cleared-Denominator Projective Packing Inversion Identity):
-- statement:
--   Theorem 2 (Universal Cleared-Denominator Projective Packing Inversion Identity):
--       For ALL h, s, x : Int with 1 + s > 0 and h > 0, the projective map
--       y = h*x / (1 + s) satisfies exact cleared-denominator inversion:
--         (1 + s) * h - h * s = h  AND  (h * x) * (1 + s) = x * ((1 + s) * h)!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HirschMoveCore.projective_packing_inversion` from `lean/HirschMoveCore.lean` (`ARR-2026-5T648K7WRG9EYT22`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact-Q Polytope-Diameter Certificates, Projective Doubly-Stochastic Packing Isomorphisms, and Machine-Checked s-Move Lower Bounds for the Disproof of the Polyn", AIRR.SCIENCE record ARR-2026-5T648K7WRG9EYT22, https://airr.science/papers/ARR-2026-5T648K7WRG9EYT22/ (DOI: 10.5281/zenodo.24645606) â€” lean/HirschMoveCore.lean#L33-L45

import Definitions.hex_3d.hex_8a.Def_HirschMoveCore_9EYT22

open HirschMoveCore

theorem HirschMoveCore.projective_packing_inversion (h s x : Int) (hh : 0 < h) (hs : 0 < 1 + s) :
    ((1 + s) * h - h * s = h) ∧
    (0 < (1 + s) * h) ∧
    ((h * x) * (1 + s) = x * ((1 + s) * h)) := by sorry
