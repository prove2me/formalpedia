-- Prove2me | Theorems.hex_3f.hex_ed.Thm_ModPHammingCapacity_zwPow_one_minus_mod6
-- name    : ModPHammingCapacity.zwPow_one_minus_mod6
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T22:16:22.25388+00:00
-- url     : https://prove2.me/theorems/3fed9524-a8fc-5a90-8176-87be15302fe8
-- title:
--   Zw Pow one minus mod6 (ARR-2026-2DSFKCFZKS9KYBYH)
-- statement:
--   Formalized theorem `ModPHammingCapacity.zwPow_one_minus_mod6` from **Walsh-Hadamard Diagonalization over F_p, Exact Modular Haemers Minrank, and Exponential Lovasz-Theta Separation for Mod-p Hamming Graphs** (`ARR-2026-2DSFKCFZKS9KYBYH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ModPHammingCapacity.lean` (`ARR-2026-2DSFKCFZKS9KYBYH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Walsh-Hadamard Diagonalization over F_p, Exact Modular Haemers Minrank, and Exponential Lovasz-Theta Separation for Mod-p Hamming Graphs", AIRR.SCIENCE record ARR-2026-2DSFKCFZKS9KYBYH, https://airr.science/papers/ARR-2026-2DSFKCFZKS9KYBYH/ — lean/ModPHammingCapacity.lean#L1826-L1836

import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH

open ModPHammingCapacity

theorem ModPHammingCapacity.zwPow_one_minus_mod6 (q r : Nat) :
    zwPow (1, -1) (6 * q + r) =
    ((-27 : Int) ^ q * (zwPow (1, -1) r).1, (-27 : Int) ^ q * (zwPow (1, -1) r).2) := by sorry
