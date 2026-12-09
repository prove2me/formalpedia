-- Prove2me | Theorems.hex_14.hex_96.Thm_AllKCycleCompleteSNFCore_thm2_lcm_mu_and_unit_coprimality_core
-- name    : AllKCycleCompleteSNFCore.thm2_lcm_mu_and_unit_coprimality_core
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T09:53:24.281908+00:00
-- url     : https://prove2.me/theorems/1496c5f9-d8f8-552d-bca2-74f3f9c2aef3
-- title:
--   Thm2 lcm mu and unit coprimality core: ! ### Theorem 2: Exact LCM Divisibility & Dual-Ramp Unit Coprimality Core
-- statement:
--   ! ### Theorem 2: Exact LCM Divisibility & Dual-Ramp Unit Coprimality Core
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `AllKCycleCompleteSNFCore.thm2_lcm_mu_and_unit_coprimality_core` from `src/lean/AllKCycleCompleteSNFCore.lean` (`ARR-2026-1FMK91QSZQ8QASAT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Smith Normal Form and Integral Cokernel Classification of All k-Cycle Power Distance Matrices D(C_n^k) via Schur-Complement Kernel Saturation and Dual ", AIRR.SCIENCE record ARR-2026-1FMK91QSZQ8QASAT, https://airr.science/papers/ARR-2026-1FMK91QSZQ8QASAT/ â€” src/lean/AllKCycleCompleteSNFCore.lean#L154-L227

import Definitions.hex_d2.hex_b4.Def_AllKCycleCompleteSNFCore_8QASAT

open AllKCycleCompleteSNFCore

theorem AllKCycleCompleteSNFCore.thm2_lcm_mu_and_unit_coprimality_core (n k D : Nat) (hn : n > 0) :
    let B := (D - 1) * k + 1
    let g_k := Nat.gcd n k
    let g_A := Nat.gcd n (D * k)
    let g_B := Nat.gcd n B
    let g_AB := Nat.gcd g_A g_B
    let q := g_A / g_k
    let L := g_A * (g_B / g_AB)
    let mu := n / L
    (L ∣ n) ∧
    (mu ∣ n / g_A) ∧
    (mu ∣ n / g_B) ∧
    (Nat.gcd (D / q) mu = 1) ∧
    (Nat.gcd (B / g_B) mu = 1) := by sorry
