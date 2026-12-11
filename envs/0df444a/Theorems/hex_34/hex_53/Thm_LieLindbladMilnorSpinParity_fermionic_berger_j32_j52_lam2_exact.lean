-- Prove2me | Theorems.hex_34.hex_53.Thm_LieLindbladMilnorSpinParity_fermionic_berger_j32_j52_lam2_exact
-- name    : LieLindbladMilnorSpinParity.fermionic_berger_j32_j52_lam2_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T08:07:08.039923+00:00
-- url     : https://prove2.me/theorems/3453b5b1-7d9a-5266-8941-cb75d6d8b8eb
-- title:
--   Fermionic berger j32 j52 lam2 exact: Theorem 5 (Exact Integer Quadratic Specializations for `j = 3/2` and `j = 5/2` at `lam = 2`):
-- statement:
--   Theorem 5 (Exact Integer Quadratic Specializations for `j = 3/2` and `j = 5/2` at `lam = 2`):
--       Directly unfolds `casimirMilnorHom` at `(d = 4, lam = 2)` and `(d = 6, lam = 2)` to prove
--       `casimirMilnorHom 4 2 k 1 = 144*k^2 - 1072*k + 275` and
--       `casimirMilnorHom 6 2 k 1 = 144*k^2 - 2352*k + 595` identically for all `k : Int`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LieLindbladMilnorSpinParity.fermionic_berger_j32_j52_lam2_exact` from `lean/LieLindbladMilnorSpinParity.lean` (`ARR-2026-7E41QKWH3P83BB30`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Complete Bakry-Emery Curvature of Compact Lie-Algebra Lindbladians: The Quantum Milnor Law, Spin-Parity Boson-Fermion Dichotomy on Berger Spheres, Qubit S", AIRR.SCIENCE record ARR-2026-7E41QKWH3P83BB30, https://airr.science/papers/ARR-2026-7E41QKWH3P83BB30/ — lean/LieLindbladMilnorSpinParity.lean#L124-L132

import Definitions.hex_95.hex_03.Def_LieLindbladMilnorSpinParity_83BB30

open LieLindbladMilnorSpinParity

theorem LieLindbladMilnorSpinParity.fermionic_berger_j32_j52_lam2_exact (k : Int) :
    (casimirMilnorHom 4 2 k 1 = 144 * k * k - 1072 * k + 275) ∧
    (casimirMilnorHom 6 2 k 1 = 144 * k * k - 2352 * k + 595) := by sorry
