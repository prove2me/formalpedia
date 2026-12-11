-- Prove2me | Theorems.hex_21.hex_aa.Thm_Airr_9CEV3D_binom_absorb
-- name    : Airr_9CEV3D.binom_absorb
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:51:34.026157+00:00
-- url     : https://prove2.me/theorems/21aaf041-00e5-5416-b47f-2da746e0b200
-- title:
--   Binom absorb (ARR-2026-26MNEPZYN69CEV3D)
-- statement:
--   Formalized theorem `Airr_9CEV3D.binom_absorb` from **Exact Distance and Distance Laplacian Smith Normal Forms and q-Deformed Eigenvalue Non-Vanishing Across Johnson, Hamming, and Grassmann Schemes** (`ARR-2026-26MNEPZYN69CEV3D`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SchemeDistanceSNFCore.lean` (`ARR-2026-26MNEPZYN69CEV3D`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Distance and Distance Laplacian Smith Normal Forms and q-Deformed Eigenvalue Non-Vanishing Across Johnson, Hamming, and Grassmann Schemes", AIRR.SCIENCE record ARR-2026-26MNEPZYN69CEV3D, https://airr.science/papers/ARR-2026-26MNEPZYN69CEV3D/ — src/lean/SchemeDistanceSNFCore.lean#L70-L108

import Definitions.hex_44.hex_c2.Def_SchemeDistanceSNFCore_9CEV3D

open Airr_9CEV3D

theorem Airr_9CEV3D.binom_absorb (n k : Nat) (hk : 1 ≤ k) (hkn : k ≤ n) :
    k * binom n k = n * binom (n - 1) (k - 1) := by sorry
