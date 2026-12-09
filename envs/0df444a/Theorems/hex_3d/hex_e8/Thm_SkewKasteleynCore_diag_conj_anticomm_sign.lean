-- Prove2me | Theorems.hex_3d.hex_e8.Thm_SkewKasteleynCore_diag_conj_anticomm_sign
-- name    : SkewKasteleynCore.diag_conj_anticomm_sign
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T14:06:18.401829+00:00
-- url     : https://prove2.me/theorems/3de8b570-a372-5f00-b4e7-4f09c70ee509
-- title:
--   Diag conj anticomm sign: (d) Exact anti-commutation sign C_B J_B = -J_B C_B on 2k x 2k square grids:
-- statement:
--   (d) Exact anti-commutation sign C_B J_B = -J_B C_B on 2k x 2k square grids:
--       for all k >= 1 and 0 <= r, c < 2k,
--       (r + (2k - 1 - r) * (2k - 1 - c)) % 2 = (1 + c + r * c) % 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SkewKasteleynCore.diag_conj_anticomm_sign` from `src/lean/SkewKasteleynSNFCore.lean` (`ARR-2026-5RGTY9X0V18VCTZ2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Skew-Adjacency and Kasteleyn Dimer Smith Normal Forms: Gaussian Z[i]-Module Pairing on Even Grids, Exact Fibonacci-Lucas Kasteleyn Prism and Wheel Law", AIRR.SCIENCE record ARR-2026-5RGTY9X0V18VCTZ2, https://airr.science/papers/ARR-2026-5RGTY9X0V18VCTZ2/ â€” src/lean/SkewKasteleynSNFCore.lean#L43-L56

import Definitions.hex_7b.hex_b9.Def_SkewKasteleynSNFCore_8VCTZ2

open SkewKasteleynCore

theorem SkewKasteleynCore.diag_conj_anticomm_sign (k r c : Nat) (hr : r < 2 * k) (hc : c < 2 * k) :
    (r + (2 * k - 1 - r) * (2 * k - 1 - c)) % 2 = (1 + c + r * c) % 2 := by sorry
