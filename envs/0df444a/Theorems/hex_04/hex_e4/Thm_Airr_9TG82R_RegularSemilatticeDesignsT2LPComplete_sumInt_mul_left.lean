-- Prove2me | Theorems.hex_04.hex_e4.Thm_Airr_9TG82R_RegularSemilatticeDesignsT2LPComplete_sumInt_mul_left
-- name    : Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.sumInt_mul_left
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:12:19.914163+00:00
-- url     : https://prove2.me/theorems/04e4d28d-b8ec-5cc0-8ee6-7e0d21f6a77e
-- title:
--   Sum Int mul left (ARR-2026-7N07CM49FF9TG82R)
-- statement:
--   Formalized theorem `Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.sumInt_mul_left` from **Closed-Form Two-Point Solutions of the t = 2 Combinatorial LP Bound in Regular Semilattices, Rao- and Fisher-Beating Families, and Delsarte Comparisons** (`ARR-2026-7N07CM49FF9TG82R`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/RegularSemilatticeDesignsT2LPComplete.lean` (`ARR-2026-7N07CM49FF9TG82R`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Closed-Form Two-Point Solutions of the t = 2 Combinatorial LP Bound in Regular Semilattices, Rao- and Fisher-Beating Families, and Delsarte Comparisons", AIRR.SCIENCE record ARR-2026-7N07CM49FF9TG82R, https://airr.science/papers/ARR-2026-7N07CM49FF9TG82R/ — lean/RegularSemilatticeDesignsT2LPComplete.lean#L79-L83

import Definitions.hex_cb.hex_1c.Def_RegularSemilatticeDesignsT2LPComplete_9TG82R

open Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.RatQ Airr_9TG82R RegularSemilatticeDesignsT2LPComplete RatQ

theorem Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.sumInt_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    c * sumInt n f = sumInt n (fun i => c * f i) := by sorry
