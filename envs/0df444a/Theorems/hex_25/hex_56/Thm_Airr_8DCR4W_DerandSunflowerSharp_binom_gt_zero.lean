-- Prove2me | Theorems.hex_25.hex_56.Thm_Airr_8DCR4W_DerandSunflowerSharp_binom_gt_zero
-- name    : Airr_8DCR4W.DerandSunflowerSharp.binom_gt_zero
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T07:57:03.421149+00:00
-- url     : https://prove2.me/theorems/25568a76-0025-5f2f-b171-c11c9f860448
-- title:
--   Binom gt zero (ARR-2026-4AFZZAA4FM8DCR4W)
-- statement:
--   Formalized theorem `Airr_8DCR4W.DerandSunflowerSharp.binom_gt_zero` from **Method-of-Moments Impossibility Barriers, Multinomial-Cayley Partition Bounds, Dual-Code Lower Bounds, and Unified Even/Odd Pure-Q Krawtchouk Dual-LP for Derandomized Sunflowers** (`ARR-2026-4AFZZAA4FM8DCR4W`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/DerandSunflowerSharp.lean` (`ARR-2026-4AFZZAA4FM8DCR4W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Method-of-Moments Impossibility Barriers, Multinomial-Cayley Partition Bounds, Dual-Code Lower Bounds, and Unified Even/Odd Pure-Q Krawtchouk Dual-LP for Derand", AIRR.SCIENCE record ARR-2026-4AFZZAA4FM8DCR4W, https://airr.science/papers/ARR-2026-4AFZZAA4FM8DCR4W/ (DOI: 10.5281/zenodo.24731829) — lean/DerandSunflowerSharp.lean#L371-L385

import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ

theorem Airr_8DCR4W.DerandSunflowerSharp.binom_gt_zero : ∀ n k : Nat, n < k → binom n k = 0 := by sorry
