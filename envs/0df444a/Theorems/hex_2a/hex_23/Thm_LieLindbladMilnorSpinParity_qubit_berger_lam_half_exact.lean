-- Prove2me | Theorems.hex_2a.hex_23.Thm_LieLindbladMilnorSpinParity_qubit_berger_lam_half_exact
-- name    : LieLindbladMilnorSpinParity.qubit_berger_lam_half_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T08:07:42.478492+00:00
-- url     : https://prove2.me/theorems/2a2349cf-2036-55bd-b16c-2a596c739ce6
-- title:
--   Qubit berger lam half exact: Theorem 10 (Exact Qubit Factorization at Berger `lam = 1/2`, Scaled Weights `(2, 2, 1)`):
-- statement:
--   Theorem 10 (Exact Qubit Factorization at Berger `lam = 1/2`, Scaled Weights `(2, 2, 1)`):
--       Scaling `(1, 1, 1/2)` by `2` gives `(2, 2, 1)` and rescales curvature `kappa = p/4` to `2*kappa = p/2`.
--       Directly unfolds `qubitCubicHom 2 2 1 p 2` to prove `8 * (p - 8) * (p^2 - 18*p + 64)`, whose smaller
--       root is `p = 9 - sqrt(17)`, i.e., `kappa = (9 - sqrt(17))/4`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LieLindbladMilnorSpinParity.qubit_berger_lam_half_exact` from `lean/LieLindbladMilnorSpinParity.lean` (`ARR-2026-7E41QKWH3P83BB30`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Complete Bakry-Emery Curvature of Compact Lie-Algebra Lindbladians: The Quantum Milnor Law, Spin-Parity Boson-Fermion Dichotomy on Berger Spheres, Qubit S", AIRR.SCIENCE record ARR-2026-7E41QKWH3P83BB30, https://airr.science/papers/ARR-2026-7E41QKWH3P83BB30/ — lean/LieLindbladMilnorSpinParity.lean#L215-L222

import Definitions.hex_95.hex_03.Def_LieLindbladMilnorSpinParity_83BB30

open LieLindbladMilnorSpinParity

theorem LieLindbladMilnorSpinParity.qubit_berger_lam_half_exact (p : Int) :
    qubitCubicHom 2 2 1 p 2 = 8 * (p - 8) * (p * p - 18 * p + 64) := by sorry
