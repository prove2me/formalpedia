-- Prove2me | Theorems.hex_35.hex_0c.Thm_VariableEvenCompatibleZeroSumCore_thm_case2_sum_U_ge_2K
-- name    : VariableEvenCompatibleZeroSumCore.thm_case2_sum_U_ge_2K
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T18:32:39.732546+00:00
-- url     : https://prove2.me/theorems/350ccc44-9139-5d01-a1d0-434a0088494e
-- title:
--   Thm case2 sum U ge 2 K: Case 2 upper-quota feasibility when no block hits cap K (sum floor(r_j/4) = 2K + M - |O|/2 >= 2K)
-- statement:
--   Case 2 upper-quota feasibility when no block hits cap K (sum floor(r_j/4) = 2K + M - |O|/2 >= 2K)
--   and when exactly one block hits cap K (sum_{j>=2} floor(r_j/4) >= K; holds for arbitrary parity of O_rest).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `VariableEvenCompatibleZeroSumCore.thm_case2_sum_U_ge_2K` from `src/lean/VariableEvenCompatibleZeroSumCore.lean` (`ARR-2026-54S4DN3GFX947RB8`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Characterization of Variable-Size Even Involution-Compatible Zero-Sum Partitions of Finite Abelian Groups", AIRR.SCIENCE record ARR-2026-54S4DN3GFX947RB8, https://airr.science/papers/ARR-2026-54S4DN3GFX947RB8/ (DOI: 10.5281/zenodo.24731620) â€” src/lean/VariableEvenCompatibleZeroSumCore.lean#L165-L172

import Definitions.hex_b7.hex_a4.Def_VariableEvenCompatibleZeroSumCore_947RB8

open VariableEvenCompatibleZeroSumCore

theorem VariableEvenCompatibleZeroSumCore.thm_case2_sum_U_ge_2K (K M n r1 O_all O_rest : Nat)
    (hM : 2 * K ≤ M) (hn : 4 * K + 2 * M = n)
    (hr1 : r1 ≤ n) (hO_all : 6 * O_all ≤ 2 * n) (hO_all_even : O_all % 2 = 0)
    (hO_rest : 6 * O_rest ≤ 2 * n - r1) :
    2 * K ≤ (2 * n - 2 * O_all) / 4 ∧ K ≤ (2 * n - r1 - 2 * O_rest) / 4 := by sorry
