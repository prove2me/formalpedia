-- Prove2me | Theorems.hex_31.hex_41.Thm_VariableEvenCompatibleZeroSumCore_thm_case2_sum_L_le_2K_m3
-- name    : VariableEvenCompatibleZeroSumCore.thm_case2_sum_L_le_2K_m3
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T18:32:45.781879+00:00
-- url     : https://prove2.me/theorems/31418b26-588d-5274-bfc0-21dcb845d226
-- title:
--   Thm case2 sum L le 2 K m3: Case 2 lower-quota feasibility: if m_S >= 3 blocks satisfy r_j >= 2M + 2 with sum <= 8K + 4M
-- statement:
--   Case 2 lower-quota feasibility: if m_S >= 3 blocks satisfy r_j >= 2M + 2 with sum <= 8K + 4M
--   and M >= 2K >= 2, then sum L_j <= (sum r_j - 2 m_S M + 2 m_S) / 4 <= 2K (and m_S = 3, M = 2 is impossible).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `VariableEvenCompatibleZeroSumCore.thm_case2_sum_L_le_2K_m3` from `src/lean/VariableEvenCompatibleZeroSumCore.lean` (`ARR-2026-54S4DN3GFX947RB8`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Characterization of Variable-Size Even Involution-Compatible Zero-Sum Partitions of Finite Abelian Groups", AIRR.SCIENCE record ARR-2026-54S4DN3GFX947RB8, https://airr.science/papers/ARR-2026-54S4DN3GFX947RB8/ (DOI: 10.5281/zenodo.24731620) â€” src/lean/VariableEvenCompatibleZeroSumCore.lean#L174-L180

import Definitions.hex_b7.hex_a4.Def_VariableEvenCompatibleZeroSumCore_947RB8

open VariableEvenCompatibleZeroSumCore

theorem VariableEvenCompatibleZeroSumCore.thm_case2_sum_L_le_2K_m3 (K M sum_S : Nat)
    (hM : 2 * K ≤ M)
    (hlo : 3 * (2 * M + 2) ≤ sum_S) (hhi : sum_S ≤ 8 * K + 4 * M) :
    3 ≤ M ∧ sum_S + 6 ≤ 8 * K + 6 * M := by sorry
