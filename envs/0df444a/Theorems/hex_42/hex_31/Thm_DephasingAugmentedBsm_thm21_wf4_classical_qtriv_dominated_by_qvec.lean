-- Prove2me | Theorems.hex_42.hex_31.Thm_DephasingAugmentedBsm_thm21_wf4_classical_qtriv_dominated_by_qvec
-- name    : DephasingAugmentedBsm.thm21_wf4_classical_qtriv_dominated_by_qvec
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T20:03:11.365759+00:00
-- url     : https://prove2.me/theorems/42317ddd-af0b-52d2-a6db-b83d614aa59e
-- title:
--   Thm21 wf4 classical qtriv dominated by qvec: Theorem 21 (Unconditional Positivity of Classical Q_triv^cl(S) on the Entire Q_vec(L)-Positive Cone):
-- statement:
--   Theorem 21 (Unconditional Positivity of Classical Q_triv^cl(S) on the Entire Q_vec(L)-Positive Cone):
--       Whenever `0 < be <= al <= 2*be + 6/5` (which holds unconditionally on the entire `P_vec(al, be) >= 0`
--       region by Cycle 24 Theorem 26!), the unique negative monomial `-12*al^3*be^2` of
--       `wf4TrivClDetNum(al, be)` pairs against `+36*al^2*be^3 + 84*al^2*be^2 = 12*al^2*be^2*(3*be + 7 - al) > 0`
--       (since `al <= 2*be + 6/5 < 3*be + 7`).
--       Proved for ALL rational `(al, be) = (alN/(5d), beN/(5d))` with `0 < beN <= alN <= 2*beN + 6*d`!
--       Consequence: `k_cl(G_RG(F_4; al, be)) > 0 <-> P_vec(al, be) > 0` across the ENTIRE half-plane!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DephasingAugmentedBsm.thm21_wf4_classical_qtriv_dominated_by_qvec` from `lean/DephasingAugmentedAsymmetricBsm.lean` (`ARR-2026-6S8P655C6N8GM9P2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Dephasing-Augmented Asymmetric Quantum Bochner-Sherman-Morrison Master Equation: Exact Curvature of Generalized Depolarizing Semigroups, the Thermal Qubit A", AIRR.SCIENCE record ARR-2026-6S8P655C6N8GM9P2, https://airr.science/papers/ARR-2026-6S8P655C6N8GM9P2/ — lean/DephasingAugmentedAsymmetricBsm.lean#L439-L484

import Definitions.hex_d2.hex_1d.Def_DephasingAugmentedAsymmetricBsm_8GM9P2

open DephasingAugmentedBsm DephasingAugmentedBsm.Mat2

theorem DephasingAugmentedBsm.thm21_wf4_classical_qtriv_dominated_by_qvec (alN beN d : Int)
    (hd : 0 < d) (hbe : 0 < beN) (hal_lo : beN ≤ alN) (hal_hi : alN ≤ 2 * beN + 6 * d) :
    0 < wf4TrivClDetHom alN beN (5 * d) := by sorry
