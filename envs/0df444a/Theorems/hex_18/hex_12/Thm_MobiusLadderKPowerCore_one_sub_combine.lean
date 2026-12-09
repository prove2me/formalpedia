-- Prove2me | Theorems.hex_18.hex_12.Thm_MobiusLadderKPowerCore_one_sub_combine
-- name    : MobiusLadderKPowerCore.one_sub_combine
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T13:22:56.250921+00:00
-- url     : https://prove2.me/theorems/1812bede-790f-5cdf-8fc4-4d002b28c397
-- title:
--   One sub combine (ARR-2026-3FRAF1JZN79X0TCH)
-- statement:
--   Formalized theorem `MobiusLadderKPowerCore.one_sub_combine` from **Exact Distance Spectrum, Universal Graham-Pollak Impossibility, Pell-Lucas Smith Normal Form, and 2-Adic Cyclotomic Pseudodeterminant Laws of Generalized k-Power Mobius Ladders M_{2n}^{(k)}** (`ARR-2026-3FRAF1JZN79X0TCH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/MobiusLadderKPowerCore.lean` (`ARR-2026-3FRAF1JZN79X0TCH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Distance Spectrum, Universal Graham-Pollak Impossibility, Pell-Lucas Smith Normal Form, and 2-Adic Cyclotomic Pseudodeterminant Laws of Generalized k-Powe", AIRR.SCIENCE record ARR-2026-3FRAF1JZN79X0TCH, https://airr.science/papers/ARR-2026-3FRAF1JZN79X0TCH/ â€” src/lean/MobiusLadderKPowerCore.lean#L221-L229

import Definitions.hex_72.hex_2f.Def_MobiusLadderKPowerCore_9X0TCH

open MobiusLadderKPowerCore MobiusLadderKPowerCore.Mat2

theorem MobiusLadderKPowerCore.one_sub_combine (s h p : Int) (hPell : h * h - 2 * p * p = s) (hSq : s * s = 1) :
    1 - s * (h + 2 * p) * (h + p) = -s * (3 * h + 4 * p) * p := by sorry
