-- Prove2me | Theorems.hex_47.hex_6b.Thm_KSumFreeDilatesSharp_conjD_case0_caseC_caseD_strict_gaps
-- name    : KSumFreeDilatesSharp.conjD_case0_caseC_caseD_strict_gaps
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:16:53.70287+00:00
-- url     : https://prove2.me/theorems/476bc004-8ad6-51ed-aae6-4cd5075558ba
-- title:
--   Conj D case0 case C case D strict gaps: Cases 0, C1, C2, C3, and D: exact strict-gap inequalities showing that EVERY
-- statement:
--   Cases 0, C1, C2, C3, and D: exact strict-gap inequalities showing that EVERY
--       non-(Case A / Case B) measurable set containing `+-(2/3, 1)` satisfies
--       `mu(P) + mu(N) < 1/9` strictly with explicit rational margins!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `KSumFreeDilatesSharp.conjD_case0_caseC_caseD_strict_gaps` from `lean/KSumFreeDilatesSharp.lean` (`ARR-2026-57BP7YTQM8956TRP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Adaptive Hybrid Two-Set Dilate Bounds (C_3=24, C_4=864), Exponential O(log s) Compression of One-Sided Dilates, Exact Sharp Quantitative L^1 Stability of Contin", AIRR.SCIENCE record ARR-2026-57BP7YTQM8956TRP, https://airr.science/papers/ARR-2026-57BP7YTQM8956TRP/ (DOI: 10.5281/zenodo.24731715) — lean/KSumFreeDilatesSharp.lean#L463-L505

import Definitions.hex_82.hex_54.Def_KSumFreeDilatesSharp_956TRP

open KSumFreeDilatesSharp

theorem KSumFreeDilatesSharp.conjD_case0_caseC_caseD_strict_gaps (D aP bP aN bN muP muN : Int)
    (hD : 0 < D) :
    -- Case 0 (one-sided Brunn-Minkowski): 5*muP <= 3*bP - 2*aP, 9*bP <= 2*D + 3*aP, D <= 9*aP
    ((D ≤ 9 * aP → 9 * bP ≤ 2 * D + 3 * aP → 5 * muP ≤ 3 * bP - 2 * aP →
        9 * muP ≤ D ∧ (27 * bP < 7 * D → 9 * muP < D))) ∧
    -- Case C1 (both P and N span lo & hi):
    ((D ≤ 9 * aP → 9 * bP ≤ 2 * D + 3 * aP →
      D ≤ 9 * aN → 9 * bN ≤ 2 * D + 3 * aN →
      9 * muP ≤ 9 * (bP - aP) - D - 3 * (bN - aN) →
      9 * muN ≤ 9 * (bN - aN) - D - 3 * (bP - aP) →
      aP ≤ bP → aN ≤ bN →
        27 * (muP + muN) ≤ 2 * D)) ∧
    -- Case C2 (P spans both lo & hi, N purely lo):
    ((D ≤ 9 * aP → 9 * bP ≤ 2 * D + 3 * aP →
      D ≤ 9 * aN → D - aN < 3 * bP → 9 * bN + 3 * bP ≤ 2 * D →
      9 * muP ≤ 9 * (bP - aP) - D - 3 * (bN - aN) →
      muN ≤ bN - aN →
        243 * (muP + muN) ≤ 11 * D)) ∧
    -- Case C3 (P spans both lo & hi, N purely hi):
    ((D ≤ 9 * aP → 9 * bP ≤ 2 * D + 3 * aP →
      9 * bN ≤ 2 * D + 3 * aN → D ≤ 3 * aN + aP → 9 * aP + 3 * bN < 2 * D →
      9 * muP ≤ 9 * (bP - aP) - D - 3 * (bN - aN) →
      muN ≤ bN - aN →
        351 * (muP + muN) < 19 * D)) ∧
    -- Case D (P purely hi, N purely lo):
    ((D ≤ 3 * aP + aN → 9 * bN + 3 * bP ≤ 2 * D →
      9 * bP ≤ 2 * D + 3 * aP → D ≤ 9 * aN →
      muP ≤ bP - aP → muN ≤ bN - aN →
        243 * (muP + muN) ≤ 7 * D)) := by sorry
