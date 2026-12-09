-- Prove2me | Theorems.hex_0f.hex_0c.Thm_AllKCycleCompleteSNFCore_thm3_layer_sum_and_divisibility_core
-- name    : AllKCycleCompleteSNFCore.thm3_layer_sum_and_divisibility_core
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T09:52:55.763263+00:00
-- url     : https://prove2.me/theorems/0f0ce490-3236-5ec4-a0a6-b4a0bc0e00df
-- title:
--   Thm3 layer sum and divisibility core: ! ### Theorem 3: Layer-Cake Transmission Sum & Direct Divisibility Core
-- statement:
--   ! ### Theorem 3: Layer-Cake Transmission Sum & Direct Divisibility Core
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `AllKCycleCompleteSNFCore.thm3_layer_sum_and_divisibility_core` from `src/lean/AllKCycleCompleteSNFCore.lean` (`ARR-2026-1FMK91QSZQ8QASAT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Smith Normal Form and Integral Cokernel Classification of All k-Cycle Power Distance Matrices D(C_n^k) via Schur-Complement Kernel Saturation and Dual ", AIRR.SCIENCE record ARR-2026-1FMK91QSZQ8QASAT, https://airr.science/papers/ARR-2026-1FMK91QSZQ8QASAT/ â€” src/lean/AllKCycleCompleteSNFCore.lean#L231-L271

import Definitions.hex_d2.hex_b4.Def_AllKCycleCompleteSNFCore_8QASAT

open AllKCycleCompleteSNFCore

theorem AllKCycleCompleteSNFCore.thm3_layer_sum_and_divisibility_core (n k D : Nat)
    (hbound : 2 * D * k ≤ n + 2 * k - 1) (hn : n ≥ 1) :
    (layerSum n k D + k * D * (D - 1) = D * (n - 1)) ∧
    (D ∣ layerSum n k D) := by sorry
