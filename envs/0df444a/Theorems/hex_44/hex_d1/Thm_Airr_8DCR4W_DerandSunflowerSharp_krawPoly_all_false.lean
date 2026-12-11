-- Prove2me | Theorems.hex_44.hex_d1.Thm_Airr_8DCR4W_DerandSunflowerSharp_krawPoly_all_false
-- name    : Airr_8DCR4W.DerandSunflowerSharp.krawPoly_all_false
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T07:59:49.844772+00:00
-- url     : https://prove2.me/theorems/44d1eb2f-cc49-5bf7-bfb9-0068a4f28d4b
-- title:
--   Kraw Poly all false: Universal evaluation of `krawPoly` at the all-zeros vector `0^m`:
-- statement:
--   Universal evaluation of `krawPoly` at the all-zeros vector `0^m`:
--       `krawPoly a b k (0^m) = biasedSum a b m k`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8DCR4W.DerandSunflowerSharp.krawPoly_all_false` from `lean/DerandSunflowerSharp.lean` (`ARR-2026-4AFZZAA4FM8DCR4W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Method-of-Moments Impossibility Barriers, Multinomial-Cayley Partition Bounds, Dual-Code Lower Bounds, and Unified Even/Odd Pure-Q Krawtchouk Dual-LP for Derand", AIRR.SCIENCE record ARR-2026-4AFZZAA4FM8DCR4W, https://airr.science/papers/ARR-2026-4AFZZAA4FM8DCR4W/ (DOI: 10.5281/zenodo.24731829) — lean/DerandSunflowerSharp.lean#L928-L940

import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ

theorem Airr_8DCR4W.DerandSunflowerSharp.krawPoly_all_false (a b m : Nat) :
    ∀ k : Nat, krawPoly (a : Int) (b : Int) k (List.replicate m false) = (biasedSum a b m k : Int) := by sorry
