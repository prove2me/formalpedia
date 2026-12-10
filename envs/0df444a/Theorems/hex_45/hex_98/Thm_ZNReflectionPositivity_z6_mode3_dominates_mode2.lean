-- Prove2me | Theorems.hex_45.hex_98.Thm_ZNReflectionPositivity_z6_mode3_dominates_mode2
-- name    : ZNReflectionPositivity.z6_mode3_dominates_mode2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T02:20:12.440017+00:00
-- url     : https://prove2.me/theorems/4598b6ef-8af5-5251-98cc-463c08b78f0c
-- title:
--   Z6 mode3 dominates mode2: Exact Z_6 mode dominance: 2(u^2 + u^{-2}) - (u + u^{-1})^2 = (u - u^{-1})^2 >= 0
-- statement:
--   Exact Z_6 mode dominance: 2(u^2 + u^{-2}) - (u + u^{-1})^2 = (u - u^{-1})^2 >= 0
--       (cleared of denominators by multiplying by u^2: 2(u^4 + 1) - (u^2 + 1)^2 = (u^2 - 1)^2).
--       Proves mode m=3 strictly dominates mode m=2 globally on Z_6!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ZNReflectionPositivity.z6_mode3_dominates_mode2` from `artifacts/ZNReflectionPositivity.lean` (`ARR-2026-10JJK0VCCS87VTQH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "A Machine-Checked Reflection-Positivity Framework for Z_N Lattice Gauge Theory, with the Z_2 Wilson Instance", AIRR.SCIENCE record ARR-2026-10JJK0VCCS87VTQH, https://airr.science/papers/ARR-2026-10JJK0VCCS87VTQH/ — artifacts/ZNReflectionPositivity.lean#L270-L279

import Definitions.hex_01.hex_2b.Def_ZNReflectionPositivity_87VTQH

open ZNReflectionPositivity

theorem ZNReflectionPositivity.z6_mode3_dominates_mode2 (u : Int) :
    2 * (u ^ 4 + 1) - (u ^ 2 + 1) ^ 2 = (u ^ 2 - 1) ^ 2 ∧ 0 ≤ (u ^ 2 - 1) ^ 2 := by sorry
