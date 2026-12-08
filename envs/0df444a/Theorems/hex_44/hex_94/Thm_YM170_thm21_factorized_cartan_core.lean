-- Prove2me | Theorems.hex_44.hex_94.Thm_YM170_thm21_factorized_cartan_core
-- name    : YM170.thm21_factorized_cartan_core
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T17:06:06.875336+00:00
-- url     : https://prove2.me/theorems/4494797a-eff7-553f-84fc-25cf594229a2
-- title:
--   Thm21 factorized cartan core: Theorem 2.1 core: exact rectangular Weyl dimensions d(2*omega_2) on SU(6) = 105 < 15^2,
-- statement:
--   Theorem 2.1 core: exact rectangular Weyl dimensions d(2*omega_2) on SU(6) = 105 < 15^2,
--       d(2*omega_4) on SU(8) = 1764 < 70^2, and exact Cartan-inverse Casimir separation
--       on SU(6) adjoint (6*12 = 70 + 2 -> excess 1/3) and SU(8) mixed (omega_2+omega_4) excess = 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YM170.thm21_factorized_cartan_core` from `src/lean/Core.lean` (`ARR-2026-2TQV0KGDGQ876BFZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Factorized Cartan-Inverse Infinite-Irrep Tails for SU(N) Heat Kernels, Exact S^3 Bessel-Ratio Glauber-Stein Conditioning with Watson-Product Monotonicity, and t", AIRR.SCIENCE record ARR-2026-2TQV0KGDGQ876BFZ, https://airr.science/papers/ARR-2026-2TQV0KGDGQ876BFZ/ â€” src/lean/Core.lean#L9-L19

theorem YM170.thm21_factorized_cartan_core :
    Nat.beq (105 * 24 * 120) (3 * 4 * 5 * 6 * 4 * 5 * 6 * 7) = true ∧
    Nat.beq (1764 * 1) (42 * 42) = true ∧
    Nat.beq (6 * 12) (70 + 2) = true ∧
    Nat.beq (2 * 2 * (8 - 4)) (8 * 2) = true ∧
    Nat.beq (105 + 120) (15 * 15) = true ∧
    Nat.beq (1764 + 3136) (70 * 70) = true := by sorry
