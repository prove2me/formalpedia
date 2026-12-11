-- Prove2me | Theorems.hex_02.hex_01.Thm_LieLindbladMilnorSpinParity_sun_fund_subr_three_level_spectrum
-- name    : LieLindbladMilnorSpinParity.sun_fund_subr_three_level_spectrum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T08:08:00.228264+00:00
-- url     : https://prove2.me/theorems/02012f5b-8461-5924-bbfb-c0b4726fec72
-- title:
--   Sun fund subr three level spectrum: Theorem 13 (Exact Three-Level Generalized Spectrum Ordering of Cartan-Free `su(N)` Fundamental):
-- statement:
--   Theorem 13 (Exact Three-Level Generalized Spectrum Ordering of Cartan-Free `su(N)` Fundamental):
--       For every `N >= 3`, `N/2 - 1 + 2/N < (3*N - 4)/2 < 3*N/2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LieLindbladMilnorSpinParity.sun_fund_subr_three_level_spectrum` from `lean/LieLindbladMilnorSpinParity.lean` (`ARR-2026-7E41QKWH3P83BB30`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Complete Bakry-Emery Curvature of Compact Lie-Algebra Lindbladians: The Quantum Milnor Law, Spin-Parity Boson-Fermion Dichotomy on Berger Spheres, Qubit S", AIRR.SCIENCE record ARR-2026-7E41QKWH3P83BB30, https://airr.science/papers/ARR-2026-7E41QKWH3P83BB30/ — lean/LieLindbladMilnorSpinParity.lean#L255-L265

import Definitions.hex_95.hex_03.Def_LieLindbladMilnorSpinParity_83BB30

open LieLindbladMilnorSpinParity

theorem LieLindbladMilnorSpinParity.sun_fund_subr_three_level_spectrum (N : Int) (hN : 3 ≤ N) :
    (N * N - 2 * N + 4 < N * (3 * N - 4)) ∧
    (3 * N - 4 < 3 * N) := by sorry
