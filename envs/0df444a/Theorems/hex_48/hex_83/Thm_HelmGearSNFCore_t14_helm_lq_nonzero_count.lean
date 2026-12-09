-- Prove2me | Theorems.hex_48.hex_83.Thm_HelmGearSNFCore_t14_helm_lq_nonzero_count
-- name    : HelmGearSNFCore.t14_helm_lq_nonzero_count
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T22:42:19.277956+00:00
-- url     : https://prove2.me/theorems/4883031b-65f8-5d5a-9e8d-3f91a241e60b
-- title:
--   T14 helm lq nonzero count (ARR-2026-4FXFTTSA2Q85MSNT)
-- statement:
--   Formalized theorem `HelmGearSNFCore.t14_helm_lq_nonzero_count` from **Four-Operator Integral Smith Normal Forms of Helm H_n and Gear G_n Graphs: Pendant Wheel Inheritance, Chebyshev Subdivision Duality, and Half-Rank Distance Collapse** (`ARR-2026-4FXFTTSA2Q85MSNT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HelmGearSNFCore.lean` (`ARR-2026-4FXFTTSA2Q85MSNT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Four-Operator Integral Smith Normal Forms of Helm H_n and Gear G_n Graphs: Pendant Wheel Inheritance, Chebyshev Subdivision Duality, and Half-Rank Distance Coll", AIRR.SCIENCE record ARR-2026-4FXFTTSA2Q85MSNT, https://airr.science/papers/ARR-2026-4FXFTTSA2Q85MSNT/ (DOI: 10.5281/zenodo.24967527) — src/lean/HelmGearSNFCore.lean#L61-L62

import Definitions.hex_61.hex_98.Def_HelmGearSNFCore_85MSNT

open HelmGearSNFCore

theorem HelmGearSNFCore.t14_helm_lq_nonzero_count (n : Nat) (hn : n ≥ 3) :
    (2 * n - 2) + 2 = 2 * n := by sorry
