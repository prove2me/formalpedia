-- Prove2me | Theorems.hex_46.hex_fc.Thm_Airr_9CEV3D_johnson_tauL_eq_n_theta1
-- name    : Airr_9CEV3D.johnson_tauL_eq_n_theta1
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:51:57.788537+00:00
-- url     : https://prove2.me/theorems/46fc1404-ebf2-51b6-a67b-9570770b68d8
-- title:
--   Johnson tau L eq n theta1 (ARR-2026-26MNEPZYN69CEV3D)
-- statement:
--   Formalized theorem `Airr_9CEV3D.johnson_tauL_eq_n_theta1` from **Exact Distance and Distance Laplacian Smith Normal Forms and q-Deformed Eigenvalue Non-Vanishing Across Johnson, Hamming, and Grassmann Schemes** (`ARR-2026-26MNEPZYN69CEV3D`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SchemeDistanceSNFCore.lean` (`ARR-2026-26MNEPZYN69CEV3D`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Distance and Distance Laplacian Smith Normal Forms and q-Deformed Eigenvalue Non-Vanishing Across Johnson, Hamming, and Grassmann Schemes", AIRR.SCIENCE record ARR-2026-26MNEPZYN69CEV3D, https://airr.science/papers/ARR-2026-26MNEPZYN69CEV3D/ — src/lean/SchemeDistanceSNFCore.lean#L144-L157

import Definitions.hex_44.hex_c2.Def_SchemeDistanceSNFCore_9CEV3D

open Airr_9CEV3D

theorem Airr_9CEV3D.johnson_tauL_eq_n_theta1 (n k : Nat) (hk : 1 ≤ k) (hkn : k ≤ n - 1) :
    johnsonTrans n k + johnsonAbsTheta1 n k = n * johnsonAbsTheta1 n k := by sorry
