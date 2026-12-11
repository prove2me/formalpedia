-- Prove2me | Theorems.hex_04.hex_9a.Thm_Airr_9CEV3D_johnson_product_balance
-- name    : Airr_9CEV3D.johnson_product_balance
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:52:04.16487+00:00
-- url     : https://prove2.me/theorems/049a7d22-a7d2-52fc-92f9-62df019eafc1
-- title:
--   Johnson product balance (ARR-2026-26MNEPZYN69CEV3D)
-- statement:
--   Formalized theorem `Airr_9CEV3D.johnson_product_balance` from **Exact Distance and Distance Laplacian Smith Normal Forms and q-Deformed Eigenvalue Non-Vanishing Across Johnson, Hamming, and Grassmann Schemes** (`ARR-2026-26MNEPZYN69CEV3D`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SchemeDistanceSNFCore.lean` (`ARR-2026-26MNEPZYN69CEV3D`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Distance and Distance Laplacian Smith Normal Forms and q-Deformed Eigenvalue Non-Vanishing Across Johnson, Hamming, and Grassmann Schemes", AIRR.SCIENCE record ARR-2026-26MNEPZYN69CEV3D, https://airr.science/papers/ARR-2026-26MNEPZYN69CEV3D/ — src/lean/SchemeDistanceSNFCore.lean#L172-L184

import Definitions.hex_44.hex_c2.Def_SchemeDistanceSNFCore_9CEV3D

open Airr_9CEV3D

theorem Airr_9CEV3D.johnson_product_balance (n k : Nat) (hk : 1 ≤ k) (hkn : k ≤ n - 1) :
    k * (n - k) * johnsonAbsTheta1 n k * binom n k =
      johnsonTrans n k * (johnsonTrans n k + johnsonAbsTheta1 n k) := by sorry
