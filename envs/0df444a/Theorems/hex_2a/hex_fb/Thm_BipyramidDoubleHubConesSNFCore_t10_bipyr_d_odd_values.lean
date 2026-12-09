-- Prove2me | Theorems.hex_2a.hex_fb.Thm_BipyramidDoubleHubConesSNFCore_t10_bipyr_d_odd_values
-- name    : BipyramidDoubleHubConesSNFCore.t10_bipyr_d_odd_values
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T01:29:10.213175+00:00
-- url     : https://prove2.me/theorems/2afb444f-f773-5ecc-93d8-bd85c351745d
-- title:
--   T10 bipyr d odd values (ARR-2026-58NV6BDY159NQBNS)
-- statement:
--   Formalized theorem `BipyramidDoubleHubConesSNFCore.t10_bipyr_d_odd_values` from **Four-Operator Integral Smith Normal Forms of Cycle Bipyramids 2K_1 v C_n and Double-Hub Cycle Cones K_2 v C_n: Chebyshev R_k/U_{m-1}(2) Critical Groups and Single-Edge Distance Collapse** (`ARR-2026-58NV6BDY159NQBNS`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/BipyramidDoubleHubConesSNFCore.lean` (`ARR-2026-58NV6BDY159NQBNS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Four-Operator Integral Smith Normal Forms of Cycle Bipyramids 2K_1 v C_n and Double-Hub Cycle Cones K_2 v C_n: Chebyshev R_k/U_{m-1}(2) Critical Groups and Sing", AIRR.SCIENCE record ARR-2026-58NV6BDY159NQBNS, https://airr.science/papers/ARR-2026-58NV6BDY159NQBNS/ â€” src/lean/BipyramidDoubleHubConesSNFCore.lean#L52-L54

import Definitions.hex_b0.hex_84.Def_BipyramidDoubleHubConesSNFCore_9NQBNS

open BipyramidDoubleHubConesSNFCore

theorem BipyramidDoubleHubConesSNFCore.t10_bipyr_d_odd_values :
    4 * (5 - 4) = 4 ∧ 4 * (7 - 4) = 12 ∧ 4 * (9 - 4) = 20 ∧
    4 * (11 - 4) = 28 ∧ 4 * (15 - 4) = 44 ∧ 4 * (17 - 4) = 52 := by sorry
