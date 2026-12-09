-- Prove2me | Theorems.hex_1d.hex_62.Thm_TwoPathSNFCycleSquare_thm4_cycle_square_mod12_exact_counts
-- name    : TwoPathSNFCycleSquare.thm4_cycle_square_mod12_exact_counts
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T18:29:24.645042+00:00
-- url     : https://prove2.me/theorems/1d6200f7-54c6-5f07-9252-8158df857e7c
-- title:
--   Thm4 cycle square mod12 exact counts: Exact mod-12 inertia count identities for `C_{4q+1}^2`:
-- statement:
--   Exact mod-12 inertia count identities for `C_{4q+1}^2`:
--   1. `3 ∣ n ∧ n % 4 = 1 ↔ n % 12 = 9` (characterizing exact nullity `n_0 = 2`);
--   2. For `n = 12*t + 1, 12*t + 5, 12*t + 9`, the exact positive inertia `1 + 2*((n-1)/4 - ((n/3)+1)/2)`
--      equals `2*t + 1`, `2*t + 1`, and `2*t + 1` respectively (asymptotic density `1/6`)!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TwoPathSNFCycleSquare.thm4_cycle_square_mod12_exact_counts` from `src/lean/TwoPathSNFCycleSquareCore.lean` (`ARR-2026-5Q81NFMHXH8CY991`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Graham-Lovasz Inverse, Smith Normal Form Collapse, and Mod-4/Mod-12 Circulant Inertia Dichotomy for Distance Matrices of 2-Paths P_n^2 and Cycle Squares C", AIRR.SCIENCE record ARR-2026-5Q81NFMHXH8CY991, https://airr.science/papers/ARR-2026-5Q81NFMHXH8CY991/ â€” src/lean/TwoPathSNFCycleSquareCore.lean#L232-L247

import Definitions.hex_99.hex_b3.Def_TwoPathSNFCycleSquareCore_8CY991

open TwoPathSNFCycleSquare

theorem TwoPathSNFCycleSquare.thm4_cycle_square_mod12_exact_counts :
    (∀ n : Nat, (n % 3 = 0 ∧ n % 4 = 1) ↔ n % 12 = 9) ∧
    (∀ t : Nat,
      (1 + 2 * ((12 * t + 1 - 1) / 4 - (((12 * t + 1) / 3) + 1) / 2) = 2 * t + 1) ∧
      (1 + 2 * ((12 * t + 5 - 1) / 4 - (((12 * t + 5) / 3) + 1) / 2) = 2 * t + 1) ∧
      (1 + 2 * ((12 * t + 9 - 1) / 4 - (((12 * t + 9) / 3) + 1) / 2) = 2 * t + 1)) := by sorry
