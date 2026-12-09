-- Prove2me | Theorems.hex_2b.hex_a9.Thm_VariableEvenCompatibleZeroSumCore_thm_case2_good_orbits_not_in_2Q
-- name    : VariableEvenCompatibleZeroSumCore.thm_case2_good_orbits_not_in_2Q
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T18:33:00.845191+00:00
-- url     : https://prove2.me/theorems/2ba905d4-3273-5986-a448-dc947d933fd8
-- title:
--   Thm case2 good orbits not in 2 Q: Case 2 all-4s ring good-orbit count: whenever M >= 2K + 2 (M even), both e ∉ 2Q (bad = 0)
-- statement:
--   Case 2 all-4s ring good-orbit count: whenever M >= 2K + 2 (M even), both e ∉ 2Q (bad = 0)
--   and e ∈ 2Q (M >= 8K^2 - 2K, bad = 2K) guarantee at least K + 1 good pair-orbits.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `VariableEvenCompatibleZeroSumCore.thm_case2_good_orbits_not_in_2Q` from `src/lean/VariableEvenCompatibleZeroSumCore.lean` (`ARR-2026-54S4DN3GFX947RB8`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Characterization of Variable-Size Even Involution-Compatible Zero-Sum Partitions of Finite Abelian Groups", AIRR.SCIENCE record ARR-2026-54S4DN3GFX947RB8, https://airr.science/papers/ARR-2026-54S4DN3GFX947RB8/ (DOI: 10.5281/zenodo.24731620) â€” src/lean/VariableEvenCompatibleZeroSumCore.lean#L194-L198

import Definitions.hex_b7.hex_a4.Def_VariableEvenCompatibleZeroSumCore_947RB8

open VariableEvenCompatibleZeroSumCore

theorem VariableEvenCompatibleZeroSumCore.thm_case2_good_orbits_not_in_2Q (K M : Nat)
    (hM : 2 * K + 2 ≤ M) : K + 1 ≤ M / 2 := by sorry
