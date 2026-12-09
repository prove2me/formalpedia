-- Prove2me | Theorems.hex_2e.hex_1e.Thm_AllKCycleCompleteSNFCore_thm1_all_kcycle_coprimality_core
-- name    : AllKCycleCompleteSNFCore.thm1_all_kcycle_coprimality_core
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T09:53:15.803031+00:00
-- url     : https://prove2.me/theorems/2e1eaca8-bb69-58b0-b67c-c08be520d034
-- title:
--   Thm1 all kcycle coprimality core: ! ### Theorem 1: Universal Coprimality & Divisibility Core
-- statement:
--   ! ### Theorem 1: Universal Coprimality & Divisibility Core
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `AllKCycleCompleteSNFCore.thm1_all_kcycle_coprimality_core` from `src/lean/AllKCycleCompleteSNFCore.lean` (`ARR-2026-1FMK91QSZQ8QASAT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Smith Normal Form and Integral Cokernel Classification of All k-Cycle Power Distance Matrices D(C_n^k) via Schur-Complement Kernel Saturation and Dual ", AIRR.SCIENCE record ARR-2026-1FMK91QSZQ8QASAT, https://airr.science/papers/ARR-2026-1FMK91QSZQ8QASAT/ â€” src/lean/AllKCycleCompleteSNFCore.lean#L80-L150

import Definitions.hex_d2.hex_b4.Def_AllKCycleCompleteSNFCore_8QASAT

open AllKCycleCompleteSNFCore

theorem AllKCycleCompleteSNFCore.thm1_all_kcycle_coprimality_core (n k D : Nat) (hn : n > 0) :
    let B := (D - 1) * k + 1
    let g_k := Nat.gcd n k
    let g_A := Nat.gcd n (D * k)
    let g_B := Nat.gcd n B
    let g_AB := Nat.gcd g_A g_B
    let q := g_A / g_k
    (Nat.gcd k B = 1) ∧
    (g_k ∣ g_A) ∧
    (Nat.gcd g_k g_B = 1) ∧
    (Nat.gcd g_k g_AB = 1) ∧
    (q ∣ D) ∧
    (g_AB ∣ q) ∧
    (Nat.gcd (D / q) (n / g_A) = 1) ∧
    (Nat.gcd (n - B) (n - B + 1) = 1) := by sorry
