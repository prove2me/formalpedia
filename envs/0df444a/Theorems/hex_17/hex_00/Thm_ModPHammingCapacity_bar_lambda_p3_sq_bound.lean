-- Prove2me | Theorems.hex_17.hex_00.Thm_ModPHammingCapacity_bar_lambda_p3_sq_bound
-- name    : ModPHammingCapacity.bar_lambda_p3_sq_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T22:16:16.329315+00:00
-- url     : https://prove2.me/theorems/1700e4e2-77d2-571a-9a5e-619275e9451c
-- title:
--   Bar lambda p3 sq bound (ARR-2026-2DSFKCFZKS9KYBYH)
-- statement:
--   Formalized theorem `ModPHammingCapacity.bar_lambda_p3_sq_bound` from **Walsh-Hadamard Diagonalization over F_p, Exact Modular Haemers Minrank, and Exponential Lovasz-Theta Separation for Mod-p Hamming Graphs** (`ARR-2026-2DSFKCFZKS9KYBYH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ModPHammingCapacity.lean` (`ARR-2026-2DSFKCFZKS9KYBYH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Walsh-Hadamard Diagonalization over F_p, Exact Modular Haemers Minrank, and Exponential Lovasz-Theta Separation for Mod-p Hamming Graphs", AIRR.SCIENCE record ARR-2026-2DSFKCFZKS9KYBYH, https://airr.science/papers/ARR-2026-2DSFKCFZKS9KYBYH/ — lean/ModPHammingCapacity.lean#L1673-L1707

import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH

open ModPHammingCapacity

theorem ModPHammingCapacity.bar_lambda_p3_sq_bound (n k : Nat) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    9 * (barLambdaP3 n k * barLambdaP3 n k) ≤ 4 * ((3 ^ n : Nat) : Int) := by sorry
