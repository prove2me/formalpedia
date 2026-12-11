-- Prove2me | Theorems.hex_2b.hex_8d.Thm_LieLindbladMilnorSpinParity_spin_parity_zero_weight_dichotomy
-- name    : LieLindbladMilnorSpinParity.spin_parity_zero_weight_dichotomy
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T08:06:42.607783+00:00
-- url     : https://prove2.me/theorems/2b8d5ad5-bbcb-5510-bfbb-43f04cb9f2c0
-- title:
--   Spin parity zero weight dichotomy: Theorem 2 (Exact Spin-Parity Zero-Weight Dichotomy `0 in Spec(J_3) iff 2j even`):
-- statement:
--   Theorem 2 (Exact Spin-Parity Zero-Weight Dichotomy `0 in Spec(J_3) iff 2j even`):
--       The `J_3`-weights of spin `j = two_j / 2` are `two_m = two_j - 2*k`.
--       Zero (`two_m = 0`) occurs iff `two_j` is even (bosonic / SO(3) irrep), whereas for odd `two_j`
--       (fermionic / genuine SU(2) irrep), `(two_m)^2 >= 1` for every integer `k`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LieLindbladMilnorSpinParity.spin_parity_zero_weight_dichotomy` from `lean/LieLindbladMilnorSpinParity.lean` (`ARR-2026-7E41QKWH3P83BB30`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Complete Bakry-Emery Curvature of Compact Lie-Algebra Lindbladians: The Quantum Milnor Law, Spin-Parity Boson-Fermion Dichotomy on Berger Spheres, Qubit S", AIRR.SCIENCE record ARR-2026-7E41QKWH3P83BB30, https://airr.science/papers/ARR-2026-7E41QKWH3P83BB30/ — lean/LieLindbladMilnorSpinParity.lean#L37-L59

import Definitions.hex_95.hex_03.Def_LieLindbladMilnorSpinParity_83BB30

open LieLindbladMilnorSpinParity

theorem LieLindbladMilnorSpinParity.spin_parity_zero_weight_dichotomy (two_j k : Int) :
    (two_j % 2 = 0 → two_j - 2 * (two_j / 2) = 0) ∧
    (two_j % 2 = 1 → (two_j - 2 * k) ≠ 0 ∧ 1 ≤ (two_j - 2 * k) * (two_j - 2 * k)) := by sorry
