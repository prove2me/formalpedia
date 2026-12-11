-- Prove2me | Theorems.hex_25.hex_1c.Thm_ModPHammingCapacity_complement_sq_mod_p
-- name    : ModPHammingCapacity.complement_sq_mod_p
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T22:13:25.867619+00:00
-- url     : https://prove2.me/theorems/251c6c07-7525-54bc-bcb9-ec802a9dd49b
-- title:
--   Complement sq mod p (ARR-2026-2DSFKCFZKS9KYBYH)
-- statement:
--   Formalized theorem `ModPHammingCapacity.complement_sq_mod_p` from **Walsh-Hadamard Diagonalization over F_p, Exact Modular Haemers Minrank, and Exponential Lovasz-Theta Separation for Mod-p Hamming Graphs** (`ARR-2026-2DSFKCFZKS9KYBYH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ModPHammingCapacity.lean` (`ARR-2026-2DSFKCFZKS9KYBYH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Walsh-Hadamard Diagonalization over F_p, Exact Modular Haemers Minrank, and Exponential Lovasz-Theta Separation for Mod-p Hamming Graphs", AIRR.SCIENCE record ARR-2026-2DSFKCFZKS9KYBYH, https://airr.science/papers/ARR-2026-2DSFKCFZKS9KYBYH/ — lean/ModPHammingCapacity.lean#L1226-L1239

import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH

open ModPHammingCapacity

theorem ModPHammingCapacity.complement_sq_mod_p (p n d : Nat) (hpn : n % p = 0) (hdn : d ≤ n) :
    ((n - d) * (n - d)) % p = (d * d) % p := by sorry
