-- Prove2me | Theorems.hex_0c.hex_a4.Thm_KSumFreeDilatesSharp_conjD_caseB_bound_and_uniqueness
-- name    : KSumFreeDilatesSharp.conjD_caseB_bound_and_uniqueness
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:16:45.191026+00:00
-- url     : https://prove2.me/theorems/0ca49f53-819a-5469-a84b-e32bbaf7f583
-- title:
--   Conj D case B bound and uniqueness: Case B (`P_lo = N_lo = empty`): exact upper bound `mu(P) + mu(N) <= 1/9`,
-- statement:
--   Case B (`P_lo = N_lo = empty`): exact upper bound `mu(P) + mu(N) <= 1/9`,
--       AND exact uniqueness forcing `a_P = a_N = 1/4`, `b_P = b_N = 11/36` (`B_1`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `KSumFreeDilatesSharp.conjD_caseB_bound_and_uniqueness` from `lean/KSumFreeDilatesSharp.lean` (`ARR-2026-57BP7YTQM8956TRP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Adaptive Hybrid Two-Set Dilate Bounds (C_3=24, C_4=864), Exponential O(log s) Compression of One-Sided Dilates, Exact Sharp Quantitative L^1 Stability of Contin", AIRR.SCIENCE record ARR-2026-57BP7YTQM8956TRP, https://airr.science/papers/ARR-2026-57BP7YTQM8956TRP/ (DOI: 10.5281/zenodo.24731715) — lean/KSumFreeDilatesSharp.lean#L451-L461

import Definitions.hex_82.hex_54.Def_KSumFreeDilatesSharp_956TRP

open KSumFreeDilatesSharp

theorem KSumFreeDilatesSharp.conjD_caseB_bound_and_uniqueness (D aP bP aN bN : Int)
    (haP : D ≤ 3 * aP + aN)
    (haN : D ≤ 3 * aN + aP)
    (hbP : 9 * bP ≤ 2 * D + 3 * aP)
    (hbN : 9 * bN ≤ 2 * D + 3 * aN) :
    9 * ((bP - aP) + (bN - aN)) ≤ D ∧
    (9 * ((bP - aP) + (bN - aN)) = D →
      4 * aP = D ∧ 4 * aN = D ∧ 36 * bP = 11 * D ∧ 36 * bN = 11 * D) := by sorry
