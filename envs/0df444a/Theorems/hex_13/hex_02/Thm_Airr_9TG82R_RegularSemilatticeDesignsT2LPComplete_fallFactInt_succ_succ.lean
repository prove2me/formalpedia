-- Prove2me | Theorems.hex_13.hex_02.Thm_Airr_9TG82R_RegularSemilatticeDesignsT2LPComplete_fallFactInt_succ_succ
-- name    : Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.fallFactInt_succ_succ
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:12:46.157418+00:00
-- url     : https://prove2.me/theorems/13020b51-02ac-5417-924a-0d7c893962f6
-- title:
--   Fall Fact Int succ succ (ARR-2026-7N07CM49FF9TG82R)
-- statement:
--   Formalized theorem `Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.fallFactInt_succ_succ` from **Closed-Form Two-Point Solutions of the t = 2 Combinatorial LP Bound in Regular Semilattices, Rao- and Fisher-Beating Families, and Delsarte Comparisons** (`ARR-2026-7N07CM49FF9TG82R`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/RegularSemilatticeDesignsT2LPComplete.lean` (`ARR-2026-7N07CM49FF9TG82R`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Closed-Form Two-Point Solutions of the t = 2 Combinatorial LP Bound in Regular Semilattices, Rao- and Fisher-Beating Families, and Delsarte Comparisons", AIRR.SCIENCE record ARR-2026-7N07CM49FF9TG82R, https://airr.science/papers/ARR-2026-7N07CM49FF9TG82R/ — lean/RegularSemilatticeDesignsT2LPComplete.lean#L2155-L2164

import Definitions.hex_cb.hex_1c.Def_RegularSemilatticeDesignsT2LPComplete_9TG82R

open Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.RatQ Airr_9TG82R RegularSemilatticeDesignsT2LPComplete RatQ

theorem Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.fallFactInt_succ_succ (x : Int) :
    ∀ r : Nat, fallFactInt (x + 1) (r + 1) = (x + 1) * fallFactInt x r := by sorry
