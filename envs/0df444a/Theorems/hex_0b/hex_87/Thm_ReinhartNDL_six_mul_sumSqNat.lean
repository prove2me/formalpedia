-- Prove2me | Theorems.hex_0b.hex_87.Thm_ReinhartNDL_six_mul_sumSqNat
-- name    : ReinhartNDL.six_mul_sumSqNat
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:35:30.219584+00:00
-- url     : https://prove2.me/theorems/0b87642b-5016-567a-91c3-0a549f5425b5
-- title:
--   Six mul sum Sq Nat (ARR-2026-0XPTDFT8VJ8JDTRK)
-- statement:
--   Formalized theorem `ReinhartNDL.six_mul_sumSqNat` from **The Exact Universal Constant 4/sqrt(3) for Reinhart's Normalized Distance Laplacian Conjecture, Sharp Aspect-Ratio Bounds, and Quantitative KPK Stability** (`ARR-2026-0XPTDFT8VJ8JDTRK`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ReinhartNormalizedDistanceLaplacianCore.lean` (`ARR-2026-0XPTDFT8VJ8JDTRK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Exact Universal Constant 4/sqrt(3) for Reinhart's Normalized Distance Laplacian Conjecture, Sharp Aspect-Ratio Bounds, and Quantitative KPK Stability", AIRR.SCIENCE record ARR-2026-0XPTDFT8VJ8JDTRK, https://airr.science/papers/ARR-2026-0XPTDFT8VJ8JDTRK/ (DOI: 10.5281/zenodo.24731540) — src/lean/ReinhartNormalizedDistanceLaplacianCore.lean#L280-L294

import Definitions.hex_34.hex_95.Def_ReinhartNormalizedDistanceLaplacianCore_8JDTRK

open ReinhartNDL

theorem ReinhartNDL.six_mul_sumSqNat (n : Nat) :
    6 * sumSqNat n + 3 * (n * n) = 2 * (n * n * n) + n := by sorry
