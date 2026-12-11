-- Prove2me | Theorems.hex_27.hex_34.Thm_ModPHammingCapacity_zwPow_one_minus_step6
-- name    : ModPHammingCapacity.zwPow_one_minus_step6
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T22:15:44.690563+00:00
-- url     : https://prove2.me/theorems/27343a81-5f6c-57ff-8197-b850e4ebee0e
-- title:
--   Zw Pow one minus step6 (ARR-2026-2DSFKCFZKS9KYBYH)
-- statement:
--   Formalized theorem `ModPHammingCapacity.zwPow_one_minus_step6` from **Walsh-Hadamard Diagonalization over F_p, Exact Modular Haemers Minrank, and Exponential Lovasz-Theta Separation for Mod-p Hamming Graphs** (`ARR-2026-2DSFKCFZKS9KYBYH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ModPHammingCapacity.lean` (`ARR-2026-2DSFKCFZKS9KYBYH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Walsh-Hadamard Diagonalization over F_p, Exact Modular Haemers Minrank, and Exponential Lovasz-Theta Separation for Mod-p Hamming Graphs", AIRR.SCIENCE record ARR-2026-2DSFKCFZKS9KYBYH, https://airr.science/papers/ARR-2026-2DSFKCFZKS9KYBYH/ — lean/ModPHammingCapacity.lean#L1816-L1824

import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH

open ModPHammingCapacity

theorem ModPHammingCapacity.zwPow_one_minus_step6 (k : Nat) :
    zwPow (1, -1) (k + 6) =
    ((-27 : Int) * (zwPow (1, -1) k).1, (-27 : Int) * (zwPow (1, -1) k).2) := by sorry
