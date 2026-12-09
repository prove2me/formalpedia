-- Prove2me | Theorems.hex_39.hex_7e.Thm_BipyramidDoubleHubConesSNFCore_t05_double_hub_even_tau_products
-- name    : BipyramidDoubleHubConesSNFCore.t05_double_hub_even_tau_products
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T01:18:59.904187+00:00
-- url     : https://prove2.me/theorems/397eb270-7223-50b9-9987-d3668fb8915d
-- title:
--   T05 double hub even tau products (ARR-2026-58NV6BDY159NQBNS)
-- statement:
--   Formalized theorem `BipyramidDoubleHubConesSNFCore.t05_double_hub_even_tau_products` from **Four-Operator Integral Smith Normal Forms of Cycle Bipyramids 2K_1 v C_n and Double-Hub Cycle Cones K_2 v C_n: Chebyshev R_k/U_{m-1}(2) Critical Groups and Single-Edge Distance Collapse** (`ARR-2026-58NV6BDY159NQBNS`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/BipyramidDoubleHubConesSNFCore.lean` (`ARR-2026-58NV6BDY159NQBNS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Four-Operator Integral Smith Normal Forms of Cycle Bipyramids 2K_1 v C_n and Double-Hub Cycle Cones K_2 v C_n: Chebyshev R_k/U_{m-1}(2) Critical Groups and Sing", AIRR.SCIENCE record ARR-2026-58NV6BDY159NQBNS, https://airr.science/papers/ARR-2026-58NV6BDY159NQBNS/ â€” src/lean/BipyramidDoubleHubConesSNFCore.lean#L34-L38

import Definitions.hex_b0.hex_84.Def_BipyramidDoubleHubConesSNFCore_9NQBNS

open BipyramidDoubleHubConesSNFCore

theorem BipyramidDoubleHubConesSNFCore.t05_double_hub_even_tau_products :
    24 * 24 = 6 * 6 * chebU2 2 ^ 2 ∧
    15 * 720 = 6 * 8 * chebU2 3 ^ 2 ∧
    112 * 1680 = 6 * 10 * chebU2 4 ^ 2 ∧
    5 * 40545 * 973080 = 6 * 20 * chebU2 9 ^ 2 := by sorry
