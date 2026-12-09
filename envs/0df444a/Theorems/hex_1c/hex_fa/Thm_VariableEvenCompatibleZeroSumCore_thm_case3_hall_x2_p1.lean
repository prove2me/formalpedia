-- Prove2me | Theorems.hex_1c.hex_fa.Thm_VariableEvenCompatibleZeroSumCore_thm_case3_hall_x2_p1
-- name    : VariableEvenCompatibleZeroSumCore.thm_case3_hall_x2_p1
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T18:33:55.657604+00:00
-- url     : https://prove2.me/theorems/1cfa50ec-544c-5c1d-a984-baffd03587ff
-- title:
--   Thm case3 hall x2 p1: Hall Case H3 (|X| = 2, p = 1): d1 + d2 <= (K - 3) + (K - 3) = (2K - 3) - 3
-- statement:
--   Hall Case H3 (|X| = 2, p = 1): d1 + d2 <= (K - 3) + (K - 3) = (2K - 3) - 3.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `VariableEvenCompatibleZeroSumCore.thm_case3_hall_x2_p1` from `src/lean/VariableEvenCompatibleZeroSumCore.lean` (`ARR-2026-54S4DN3GFX947RB8`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Characterization of Variable-Size Even Involution-Compatible Zero-Sum Partitions of Finite Abelian Groups", AIRR.SCIENCE record ARR-2026-54S4DN3GFX947RB8, https://airr.science/papers/ARR-2026-54S4DN3GFX947RB8/ (DOI: 10.5281/zenodo.24731620) â€” src/lean/VariableEvenCompatibleZeroSumCore.lean#L264-L268

import Definitions.hex_b7.hex_a4.Def_VariableEvenCompatibleZeroSumCore_947RB8

open VariableEvenCompatibleZeroSumCore

theorem VariableEvenCompatibleZeroSumCore.thm_case3_hall_x2_p1 (K d1 d2 : Nat)
    (hK : 4 ≤ K) (hd1 : d1 ≤ K - 3) (hd2 : d2 ≤ K - 3) :
    d1 + d2 ≤ (2 * K - 3) - 3 := by sorry
