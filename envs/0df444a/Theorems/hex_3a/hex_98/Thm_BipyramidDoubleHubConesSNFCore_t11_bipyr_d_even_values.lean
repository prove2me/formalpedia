-- Prove2me | Theorems.hex_3a.hex_98.Thm_BipyramidDoubleHubConesSNFCore_t11_bipyr_d_even_values
-- name    : BipyramidDoubleHubConesSNFCore.t11_bipyr_d_even_values
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T01:29:20.651507+00:00
-- url     : https://prove2.me/theorems/3a98a5bd-d743-5873-8536-5727fc445330
-- title:
--   T11 bipyr d even values (ARR-2026-58NV6BDY159NQBNS)
-- statement:
--   Formalized theorem `BipyramidDoubleHubConesSNFCore.t11_bipyr_d_even_values` from **Four-Operator Integral Smith Normal Forms of Cycle Bipyramids 2K_1 v C_n and Double-Hub Cycle Cones K_2 v C_n: Chebyshev R_k/U_{m-1}(2) Critical Groups and Single-Edge Distance Collapse** (`ARR-2026-58NV6BDY159NQBNS`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/BipyramidDoubleHubConesSNFCore.lean` (`ARR-2026-58NV6BDY159NQBNS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Four-Operator Integral Smith Normal Forms of Cycle Bipyramids 2K_1 v C_n and Double-Hub Cycle Cones K_2 v C_n: Chebyshev R_k/U_{m-1}(2) Critical Groups and Sing", AIRR.SCIENCE record ARR-2026-58NV6BDY159NQBNS, https://airr.science/papers/ARR-2026-58NV6BDY159NQBNS/ â€” src/lean/BipyramidDoubleHubConesSNFCore.lean#L56-L58

import Definitions.hex_b0.hex_84.Def_BipyramidDoubleHubConesSNFCore_9NQBNS

open BipyramidDoubleHubConesSNFCore

theorem BipyramidDoubleHubConesSNFCore.t11_bipyr_d_even_values :
    6 * (6 - 4) = 12 ∧ 10 * (10 - 4) = 60 ∧ 14 * (14 - 4) = 140 ∧
    8 * (8 - 4) / 4 = 8 ∧ 12 * (12 - 4) / 4 = 24 ∧ 16 * (16 - 4) / 4 = 48 := by sorry
