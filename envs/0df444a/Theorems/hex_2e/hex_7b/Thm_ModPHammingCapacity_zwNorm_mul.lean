-- Prove2me | Theorems.hex_2e.hex_7b.Thm_ModPHammingCapacity_zwNorm_mul
-- name    : ModPHammingCapacity.zwNorm_mul
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T22:14:26.172026+00:00
-- url     : https://prove2.me/theorems/2e7bcce3-1665-5624-9bc5-305f7233f034
-- title:
--   Zw Norm mul (ARR-2026-2DSFKCFZKS9KYBYH)
-- statement:
--   Formalized theorem `ModPHammingCapacity.zwNorm_mul` from **Walsh-Hadamard Diagonalization over F_p, Exact Modular Haemers Minrank, and Exponential Lovasz-Theta Separation for Mod-p Hamming Graphs** (`ARR-2026-2DSFKCFZKS9KYBYH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ModPHammingCapacity.lean` (`ARR-2026-2DSFKCFZKS9KYBYH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Walsh-Hadamard Diagonalization over F_p, Exact Modular Haemers Minrank, and Exponential Lovasz-Theta Separation for Mod-p Hamming Graphs", AIRR.SCIENCE record ARR-2026-2DSFKCFZKS9KYBYH, https://airr.science/papers/ARR-2026-2DSFKCFZKS9KYBYH/ — lean/ModPHammingCapacity.lean#L1435-L1469

import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH

open ModPHammingCapacity

theorem ModPHammingCapacity.zwNorm_mul (u v : Int × Int) :
    zwNorm (zwMul u v) = zwNorm u * zwNorm v := by sorry
