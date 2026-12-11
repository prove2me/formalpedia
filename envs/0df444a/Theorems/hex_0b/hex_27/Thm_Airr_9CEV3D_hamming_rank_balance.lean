-- Prove2me | Theorems.hex_0b.hex_27.Thm_Airr_9CEV3D_hamming_rank_balance
-- name    : Airr_9CEV3D.hamming_rank_balance
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:49:49.46161+00:00
-- url     : https://prove2.me/theorems/0b272cd1-4587-5d7e-874c-26bcae58c014
-- title:
--   Hamming rank balance (ARR-2026-26MNEPZYN69CEV3D)
-- statement:
--   Formalized theorem `Airr_9CEV3D.hamming_rank_balance` from **Exact Distance and Distance Laplacian Smith Normal Forms and q-Deformed Eigenvalue Non-Vanishing Across Johnson, Hamming, and Grassmann Schemes** (`ARR-2026-26MNEPZYN69CEV3D`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SchemeDistanceSNFCore.lean` (`ARR-2026-26MNEPZYN69CEV3D`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Distance and Distance Laplacian Smith Normal Forms and q-Deformed Eigenvalue Non-Vanishing Across Johnson, Hamming, and Grassmann Schemes", AIRR.SCIENCE record ARR-2026-26MNEPZYN69CEV3D, https://airr.science/papers/ARR-2026-26MNEPZYN69CEV3D/ — src/lean/SchemeDistanceSNFCore.lean#L208-L214

import Definitions.hex_44.hex_c2.Def_SchemeDistanceSNFCore_9CEV3D

open Airr_9CEV3D

theorem Airr_9CEV3D.hamming_rank_balance (n q N : Nat) (hq : 2 ≤ q) (h2r : 2 * hammingRank n q ≤ N) :
    1 + hammingRank n q + (N - 2 * hammingRank n q) + n + n * (q - 2) = N := by sorry
