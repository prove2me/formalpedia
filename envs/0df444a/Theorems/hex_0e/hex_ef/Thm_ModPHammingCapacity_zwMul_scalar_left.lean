-- Prove2me | Theorems.hex_0e.hex_ef.Thm_ModPHammingCapacity_zwMul_scalar_left
-- name    : ModPHammingCapacity.zwMul_scalar_left
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T22:15:02.463411+00:00
-- url     : https://prove2.me/theorems/0eef58b6-026a-568c-bf8c-db8f0791fc85
-- title:
--   Zw Mul scalar left: Helper: fast algebraic evaluation of zwPow (1, -1) (6 * q + r) = (-27)^q * zwPow (1, -1) r
-- statement:
--   Helper: fast algebraic evaluation of zwPow (1, -1) (6 * q + r) = (-27)^q * zwPow (1, -1) r.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ModPHammingCapacity.zwMul_scalar_left` from `lean/ModPHammingCapacity.lean` (`ARR-2026-2DSFKCFZKS9KYBYH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Walsh-Hadamard Diagonalization over F_p, Exact Modular Haemers Minrank, and Exponential Lovasz-Theta Separation for Mod-p Hamming Graphs", AIRR.SCIENCE record ARR-2026-2DSFKCFZKS9KYBYH, https://airr.science/papers/ARR-2026-2DSFKCFZKS9KYBYH/ — lean/ModPHammingCapacity.lean#L1807-L1814

import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH

open ModPHammingCapacity

theorem ModPHammingCapacity.zwMul_scalar_left (c : Int) (u v : Int × Int) :
    zwMul (c * u.1, c * u.2) v = (c * (zwMul u v).1, c * (zwMul u v).2) := by sorry
