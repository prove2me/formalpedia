-- Prove2me | Theorems.hex_18.hex_ba.Thm_Airr_9TG82R_RegularSemilatticeDesignsT2LPComplete_evalPoly_fallFact
-- name    : Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.evalPoly_fallFact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:15:00.751678+00:00
-- url     : https://prove2.me/theorems/18ba1708-edc5-5693-8dd4-342d1b384a72
-- title:
--   Eval Poly fall Fact (ARR-2026-7N07CM49FF9TG82R)
-- statement:
--   Formalized theorem `Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.evalPoly_fallFact` from **Closed-Form Two-Point Solutions of the t = 2 Combinatorial LP Bound in Regular Semilattices, Rao- and Fisher-Beating Families, and Delsarte Comparisons** (`ARR-2026-7N07CM49FF9TG82R`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/RegularSemilatticeDesignsT2LPComplete.lean` (`ARR-2026-7N07CM49FF9TG82R`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Closed-Form Two-Point Solutions of the t = 2 Combinatorial LP Bound in Regular Semilattices, Rao- and Fisher-Beating Families, and Delsarte Comparisons", AIRR.SCIENCE record ARR-2026-7N07CM49FF9TG82R, https://airr.science/papers/ARR-2026-7N07CM49FF9TG82R/ — lean/RegularSemilatticeDesignsT2LPComplete.lean#L2318-L2325

import Definitions.hex_cb.hex_1c.Def_RegularSemilatticeDesignsT2LPComplete_9TG82R

open Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.RatQ Airr_9TG82R RegularSemilatticeDesignsT2LPComplete RatQ

theorem Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.evalPoly_fallFact (c0 c1 x : Int) :
    ∀ r : Nat, evalPoly (polyFallFact c0 c1 r) x = fallFactInt (c0 + c1 * x) r := by sorry
