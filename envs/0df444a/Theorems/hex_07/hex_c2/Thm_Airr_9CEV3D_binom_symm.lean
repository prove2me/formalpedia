-- Prove2me | Theorems.hex_07.hex_c2.Thm_Airr_9CEV3D_binom_symm
-- name    : Airr_9CEV3D.binom_symm
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:51:24.826151+00:00
-- url     : https://prove2.me/theorems/07c204c2-724a-52e2-8e85-e5e271d4a724
-- title:
--   Binom symm (ARR-2026-26MNEPZYN69CEV3D)
-- statement:
--   Formalized theorem `Airr_9CEV3D.binom_symm` from **Exact Distance and Distance Laplacian Smith Normal Forms and q-Deformed Eigenvalue Non-Vanishing Across Johnson, Hamming, and Grassmann Schemes** (`ARR-2026-26MNEPZYN69CEV3D`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SchemeDistanceSNFCore.lean` (`ARR-2026-26MNEPZYN69CEV3D`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Distance and Distance Laplacian Smith Normal Forms and q-Deformed Eigenvalue Non-Vanishing Across Johnson, Hamming, and Grassmann Schemes", AIRR.SCIENCE record ARR-2026-26MNEPZYN69CEV3D, https://airr.science/papers/ARR-2026-26MNEPZYN69CEV3D/ — src/lean/SchemeDistanceSNFCore.lean#L49-L68

import Definitions.hex_44.hex_c2.Def_SchemeDistanceSNFCore_9CEV3D

open Airr_9CEV3D

theorem Airr_9CEV3D.binom_symm (m j : Nat) (hjm : j ≤ m) : binom m j = binom m (m - j) := by sorry
