-- Prove2me | Theorems.hex_17.hex_e6.Thm_Airr_9TG82R_RegularSemilatticeDesignsT2LPComplete_binomNat_mul_fact
-- name    : Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.binomNat_mul_fact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:14:12.969438+00:00
-- url     : https://prove2.me/theorems/17e635de-0b68-55e7-b41b-6cfb8f4e1e50
-- title:
--   Binom Nat mul fact (ARR-2026-7N07CM49FF9TG82R)
-- statement:
--   Formalized theorem `Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.binomNat_mul_fact` from **Closed-Form Two-Point Solutions of the t = 2 Combinatorial LP Bound in Regular Semilattices, Rao- and Fisher-Beating Families, and Delsarte Comparisons** (`ARR-2026-7N07CM49FF9TG82R`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/RegularSemilatticeDesignsT2LPComplete.lean` (`ARR-2026-7N07CM49FF9TG82R`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Closed-Form Two-Point Solutions of the t = 2 Combinatorial LP Bound in Regular Semilattices, Rao- and Fisher-Beating Families, and Delsarte Comparisons", AIRR.SCIENCE record ARR-2026-7N07CM49FF9TG82R, https://airr.science/papers/ARR-2026-7N07CM49FF9TG82R/ — lean/RegularSemilatticeDesignsT2LPComplete.lean#L2166-L2204

import Definitions.hex_cb.hex_1c.Def_RegularSemilatticeDesignsT2LPComplete_9TG82R

open Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.RatQ Airr_9TG82R RegularSemilatticeDesignsT2LPComplete RatQ

theorem Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.binomNat_mul_fact (n : Nat) :
    ∀ r : Nat, (binomNat n r : Int) * (factNat r : Int) = fallFactInt (n : Int) r := by sorry
