-- Prove2me | Theorems.hex_1f.hex_56.Thm_HelmGearSNFCore_t07_fib_even_values
-- name    : HelmGearSNFCore.t07_fib_even_values
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T22:41:28.628868+00:00
-- url     : https://prove2.me/theorems/1f561abe-472a-55ce-92de-bf3530dbbd5e
-- title:
--   T07 fib even values (ARR-2026-4FXFTTSA2Q85MSNT)
-- statement:
--   Formalized theorem `HelmGearSNFCore.t07_fib_even_values` from **Four-Operator Integral Smith Normal Forms of Helm H_n and Gear G_n Graphs: Pendant Wheel Inheritance, Chebyshev Subdivision Duality, and Half-Rank Distance Collapse** (`ARR-2026-4FXFTTSA2Q85MSNT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HelmGearSNFCore.lean` (`ARR-2026-4FXFTTSA2Q85MSNT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Four-Operator Integral Smith Normal Forms of Helm H_n and Gear G_n Graphs: Pendant Wheel Inheritance, Chebyshev Subdivision Duality, and Half-Rank Distance Coll", AIRR.SCIENCE record ARR-2026-4FXFTTSA2Q85MSNT, https://airr.science/papers/ARR-2026-4FXFTTSA2Q85MSNT/ (DOI: 10.5281/zenodo.24967527) — src/lean/HelmGearSNFCore.lean#L42-L43

import Definitions.hex_61.hex_98.Def_HelmGearSNFCore_85MSNT

open HelmGearSNFCore

theorem HelmGearSNFCore.t07_fib_even_values :
    fib 4 = 3 ∧ fib 6 = 8 ∧ fib 8 = 21 ∧ fib 10 = 55 := by sorry
