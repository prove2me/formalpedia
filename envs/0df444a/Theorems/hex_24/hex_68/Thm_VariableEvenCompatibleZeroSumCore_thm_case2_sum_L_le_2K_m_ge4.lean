-- Prove2me | Theorems.hex_24.hex_68.Thm_VariableEvenCompatibleZeroSumCore_thm_case2_sum_L_le_2K_m_ge4
-- name    : VariableEvenCompatibleZeroSumCore.thm_case2_sum_L_le_2K_m_ge4
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T18:32:51.44221+00:00
-- url     : https://prove2.me/theorems/2468f42d-ae20-599e-9ac4-0433f24d92a4
-- title:
--   Thm case2 sum L le 2 K m ge4 (ARR-2026-54S4DN3GFX947RB8)
-- statement:
--   Formalized theorem `VariableEvenCompatibleZeroSumCore.thm_case2_sum_L_le_2K_m_ge4` from **Complete Characterization of Variable-Size Even Involution-Compatible Zero-Sum Partitions of Finite Abelian Groups** (`ARR-2026-54S4DN3GFX947RB8`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/VariableEvenCompatibleZeroSumCore.lean` (`ARR-2026-54S4DN3GFX947RB8`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Characterization of Variable-Size Even Involution-Compatible Zero-Sum Partitions of Finite Abelian Groups", AIRR.SCIENCE record ARR-2026-54S4DN3GFX947RB8, https://airr.science/papers/ARR-2026-54S4DN3GFX947RB8/ (DOI: 10.5281/zenodo.24731620) â€” src/lean/VariableEvenCompatibleZeroSumCore.lean#L182-L192

import Definitions.hex_b7.hex_a4.Def_VariableEvenCompatibleZeroSumCore_947RB8

open VariableEvenCompatibleZeroSumCore

theorem VariableEvenCompatibleZeroSumCore.thm_case2_sum_L_le_2K_m_ge4 (K M mS sum_S : Nat)
    (hM : 2 ≤ M) (hmS : 4 ≤ mS)
    (hhi : sum_S ≤ 8 * K + 4 * M) :
    sum_S + 2 * mS ≤ 8 * K + 2 * mS * M := by sorry
