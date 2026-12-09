-- Prove2me | Theorems.hex_16.hex_04.Thm_VariableEvenCompatibleZeroSumCore_thm_case3_hall_x2_3p_gt_K_i_ge2_M_ge7
-- name    : VariableEvenCompatibleZeroSumCore.thm_case3_hall_x2_3p_gt_K_i_ge2_M_ge7
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T18:34:25.12111+00:00
-- url     : https://prove2.me/theorems/16044411-2b61-5163-a904-b6c9f8a49379
-- title:
--   Thm case3 hall x2 3p gt K i ge2 M ge7 (ARR-2026-54S4DN3GFX947RB8)
-- statement:
--   Formalized theorem `VariableEvenCompatibleZeroSumCore.thm_case3_hall_x2_3p_gt_K_i_ge2_M_ge7` from **Complete Characterization of Variable-Size Even Involution-Compatible Zero-Sum Partitions of Finite Abelian Groups** (`ARR-2026-54S4DN3GFX947RB8`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/VariableEvenCompatibleZeroSumCore.lean` (`ARR-2026-54S4DN3GFX947RB8`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Characterization of Variable-Size Even Involution-Compatible Zero-Sum Partitions of Finite Abelian Groups", AIRR.SCIENCE record ARR-2026-54S4DN3GFX947RB8, https://airr.science/papers/ARR-2026-54S4DN3GFX947RB8/ (DOI: 10.5281/zenodo.24731620) â€” src/lean/VariableEvenCompatibleZeroSumCore.lean#L299-L303

import Definitions.hex_b7.hex_a4.Def_VariableEvenCompatibleZeroSumCore_947RB8

open VariableEvenCompatibleZeroSumCore

theorem VariableEvenCompatibleZeroSumCore.thm_case3_hall_x2_3p_gt_K_i_ge2_M_ge7 (Mtot d1 di d_partner sum_other : Nat)
    (hM : 7 ≤ Mtot) (hord1 : di ≤ d1) (hord2 : d_partner ≤ di)
    (hd1_in : d1 ≤ sum_other) (htot : di + d_partner + sum_other = Mtot) :
    3 ≤ sum_other := by sorry
