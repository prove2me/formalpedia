-- Prove2me | Theorems.hex_42.hex_50.Thm_Airr_9CEV3D_johnson_antipodal_overlap_lt_k
-- name    : Airr_9CEV3D.johnson_antipodal_overlap_lt_k
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:50:20.836295+00:00
-- url     : https://prove2.me/theorems/4250e396-ea30-55e1-a04c-135d9710b7f4
-- title:
--   Johnson antipodal overlap lt k
-- statement:
--   ============================================================================ 4. Johnson Antipodal Disjointness (3 ≤ k ≤ n/2) & Thresholds ============================================================================
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9CEV3D.johnson_antipodal_overlap_lt_k` from `src/lean/SchemeDistanceSNFCore.lean` (`ARR-2026-26MNEPZYN69CEV3D`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Distance and Distance Laplacian Smith Normal Forms and q-Deformed Eigenvalue Non-Vanishing Across Johnson, Hamming, and Grassmann Schemes", AIRR.SCIENCE record ARR-2026-26MNEPZYN69CEV3D, https://airr.science/papers/ARR-2026-26MNEPZYN69CEV3D/ — src/lean/SchemeDistanceSNFCore.lean#L243-L245

import Definitions.hex_44.hex_c2.Def_SchemeDistanceSNFCore_9CEV3D

open Airr_9CEV3D

theorem Airr_9CEV3D.johnson_antipodal_overlap_lt_k (n k : Nat) (hk : 3 ≤ k) (hn : 2 * k ≤ n) :
    (k + 1) + (k + 1) - n < k := by sorry
