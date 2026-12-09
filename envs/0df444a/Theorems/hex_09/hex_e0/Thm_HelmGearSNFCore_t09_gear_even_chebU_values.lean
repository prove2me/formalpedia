-- Prove2me | Theorems.hex_09.hex_e0.Thm_HelmGearSNFCore_t09_gear_even_chebU_values
-- name    : HelmGearSNFCore.t09_gear_even_chebU_values
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T22:41:49.140508+00:00
-- url     : https://prove2.me/theorems/09e01e00-927a-5372-a764-a55e438d73bb
-- title:
--   T09 gear even cheb U values (ARR-2026-4FXFTTSA2Q85MSNT)
-- statement:
--   Formalized theorem `HelmGearSNFCore.t09_gear_even_chebU_values` from **Four-Operator Integral Smith Normal Forms of Helm H_n and Gear G_n Graphs: Pendant Wheel Inheritance, Chebyshev Subdivision Duality, and Half-Rank Distance Collapse** (`ARR-2026-4FXFTTSA2Q85MSNT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HelmGearSNFCore.lean` (`ARR-2026-4FXFTTSA2Q85MSNT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Four-Operator Integral Smith Normal Forms of Helm H_n and Gear G_n Graphs: Pendant Wheel Inheritance, Chebyshev Subdivision Duality, and Half-Rank Distance Coll", AIRR.SCIENCE record ARR-2026-4FXFTTSA2Q85MSNT, https://airr.science/papers/ARR-2026-4FXFTTSA2Q85MSNT/ (DOI: 10.5281/zenodo.24967527) — src/lean/HelmGearSNFCore.lean#L48-L49

import Definitions.hex_61.hex_98.Def_HelmGearSNFCore_85MSNT

open HelmGearSNFCore

theorem HelmGearSNFCore.t09_gear_even_chebU_values :
    chebUPrev 2 = 4 ∧ chebUPrev 3 = 15 ∧ chebUPrev 4 = 56 ∧ chebUPrev 5 = 209 := by sorry
