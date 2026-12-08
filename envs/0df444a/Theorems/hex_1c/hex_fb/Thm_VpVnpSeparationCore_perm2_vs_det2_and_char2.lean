-- Prove2me | Theorems.hex_1c.hex_fb.Thm_VpVnpSeparationCore_perm2_vs_det2_and_char2
-- name    : VpVnpSeparationCore.perm2_vs_det2_and_char2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T07:34:33.454918+00:00
-- url     : https://prove2.me/theorems/1cfb0234-110c-5116-bfb6-ec609d5bbc73
-- title:
--   Perm2 vs det2 and char2: Theorem 2 (Universal 2x2 Permanent-vs-Determinant Separation & Char-2 Collapse):
-- statement:
--   Theorem 2 (Universal 2x2 Permanent-vs-Determinant Separation & Char-2 Collapse):
--       For ALL M in Mat2:
--         perm2 M - det2 M = 2 * (M.b * M.c),
--         perm2 M + det2 M = 2 * (M.a * M.d),
--         and (perm2 M - det2 M) % 2 = 0 (mod-2 collapse over F_2)!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `VpVnpSeparationCore.perm2_vs_det2_and_char2` from `lean/VpVnpSeparationCore.lean` (`ARR-2026-1E5QXZDKD291RAWQ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Lean 4 Kernel and Exact Zero-Float Certificates for OpenAI's VP != VNP Separation Preprint", AIRR.SCIENCE record ARR-2026-1E5QXZDKD291RAWQ, https://airr.science/papers/ARR-2026-1E5QXZDKD291RAWQ/ (DOI: 10.5281/zenodo.24648125) â€” lean/VpVnpSeparationCore.lean#L102-L115

import Definitions.hex_1b.hex_11.Def_VpVnpSeparationCore_91RAWQ

open VpVnpSeparationCore

theorem VpVnpSeparationCore.perm2_vs_det2_and_char2 (M : Mat2) :
    (perm2 M - det2 M = 2 * (M.b * M.c)) ∧
    (perm2 M + det2 M = 2 * (M.a * M.d)) ∧
    ((perm2 M - det2 M) % 2 = 0) := by sorry
