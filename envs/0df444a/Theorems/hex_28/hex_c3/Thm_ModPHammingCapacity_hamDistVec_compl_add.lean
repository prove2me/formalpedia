-- Prove2me | Theorems.hex_28.hex_c3.Thm_ModPHammingCapacity_hamDistVec_compl_add
-- name    : ModPHammingCapacity.hamDistVec_compl_add
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T22:12:57.768723+00:00
-- url     : https://prove2.me/theorems/28c3a528-2baf-5d1d-8f1c-49a8ddd2e303
-- title:
--   Ham Dist Vec compl add (ARR-2026-2DSFKCFZKS9KYBYH)
-- statement:
--   Formalized theorem `ModPHammingCapacity.hamDistVec_compl_add` from **Walsh-Hadamard Diagonalization over F_p, Exact Modular Haemers Minrank, and Exponential Lovasz-Theta Separation for Mod-p Hamming Graphs** (`ARR-2026-2DSFKCFZKS9KYBYH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ModPHammingCapacity.lean` (`ARR-2026-2DSFKCFZKS9KYBYH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Walsh-Hadamard Diagonalization over F_p, Exact Modular Haemers Minrank, and Exponential Lovasz-Theta Separation for Mod-p Hamming Graphs", AIRR.SCIENCE record ARR-2026-2DSFKCFZKS9KYBYH, https://airr.science/papers/ARR-2026-2DSFKCFZKS9KYBYH/ — lean/ModPHammingCapacity.lean#L884-L897

import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH

open ModPHammingCapacity

theorem ModPHammingCapacity.hamDistVec_compl_add : ∀ {n : Nat} (x y : Fin n → Bool),
    hamDistVec (bitComplVec x) y + hamDistVec x y = n := by sorry
