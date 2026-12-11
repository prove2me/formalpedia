-- Prove2me | Theorems.hex_2b.hex_cc.Thm_LieLindbladMilnorSpinParity_qubit_cubic_three_regimes_exact
-- name    : LieLindbladMilnorSpinParity.qubit_cubic_three_regimes_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T08:07:33.311796+00:00
-- url     : https://prove2.me/theorems/2bcc5e1e-ef27-5e6b-9fce-0a9334777530
-- title:
--   Qubit cubic three regimes exact: Theorem 8 (Exact Factorizations of the Qubit Symmetric Cubic Across All 3 Regimes):
-- statement:
--   Theorem 8 (Exact Factorizations of the Qubit Symmetric Cubic Across All 3 Regimes):
--       (a) Isotropic `(1, 1, 1)`: `P(1, 1, 1, k) = (2*k - 3)*(k - 3)^2`.
--       (b) Berger `(1, 1, lam)`: `P(1, 1, lam, k) = (k - (2*lam + 1))*(2*lam*k^2 - (2*lam^2 + 6*lam + 1)*k + (2*lam + 1)^2)`.
--       (c) Sub-Riemannian `(w1, w2, 0)`: `P(w1, w2, 0, k) = -(w1*w2)^2*(k - w1)*(k - w2)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LieLindbladMilnorSpinParity.qubit_cubic_three_regimes_exact` from `lean/LieLindbladMilnorSpinParity.lean` (`ARR-2026-7E41QKWH3P83BB30`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Complete Bakry-Emery Curvature of Compact Lie-Algebra Lindbladians: The Quantum Milnor Law, Spin-Parity Boson-Fermion Dichotomy on Berger Spheres, Qubit S", AIRR.SCIENCE record ARR-2026-7E41QKWH3P83BB30, https://airr.science/papers/ARR-2026-7E41QKWH3P83BB30/ — lean/LieLindbladMilnorSpinParity.lean#L188-L198

import Definitions.hex_95.hex_03.Def_LieLindbladMilnorSpinParity_83BB30

open LieLindbladMilnorSpinParity

theorem LieLindbladMilnorSpinParity.qubit_cubic_three_regimes_exact (w1 w2 lam k : Int) :
    (qubitCubic 1 1 1 k = (2 * k - 3) * (k - 3) * (k - 3)) ∧
    (qubitCubic 1 1 lam k = (k - (2 * lam + 1)) *
      (2 * lam * k * k - (2 * lam * lam + 6 * lam + 1) * k + (2 * lam + 1) * (2 * lam + 1))) ∧
    (qubitCubic w1 w2 0 k = -(w1 * w2) * (w1 * w2) * (k - w1) * (k - w2)) := by sorry
