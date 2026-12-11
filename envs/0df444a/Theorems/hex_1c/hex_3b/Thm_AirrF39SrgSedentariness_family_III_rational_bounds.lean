-- Prove2me | Theorems.hex_1c.hex_3b.Thm_AirrF39SrgSedentariness_family_III_rational_bounds
-- name    : AirrF39SrgSedentariness.family_III_rational_bounds
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T08:28:47.388605+00:00
-- url     : https://prove2.me/theorems/1c3b9c56-4304-5be2-a857-7b6d03571aaf
-- title:
--   Family III rational bounds: Rational bounds certifying `M = f + 2*b/(pi*a) <= (3/2)*f` for all `r >= 1` in Family IIIb
-- statement:
--   Rational bounds certifying `M = f + 2*b/(pi*a) <= (3/2)*f` for all `r >= 1` in Family IIIb
--       and `16 / (15 * (22/7)^2) > 1/10`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `AirrF39SrgSedentariness.family_III_rational_bounds` from `src/lean/SrgSedentarinessCore.lean` (`ARR-2026-0TA2AHZ1PZ82691G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Classification of Vertex Sedentariness for Strongly Regular Graphs via Monic-Trinomial Algebraic Integers and Exact Spectral Lower Bounds", AIRR.SCIENCE record ARR-2026-0TA2AHZ1PZ82691G, https://airr.science/papers/ARR-2026-0TA2AHZ1PZ82691G/ (DOI: 10.5281/zenodo.24731622) — src/lean/SrgSedentarinessCore.lean#L349-L360

import Definitions.hex_37.hex_29.Def_SrgSedentarinessCore_82691G

open AirrF39SrgSedentariness

theorem AirrF39SrgSedentariness.family_III_rational_bounds (r : Nat) (hr : r ≥ 1) :
    4 * (r + 1) ≤ 3 * r * (2 * r + 1) ∧ 15 * 22 * 22 * 10 < 16 * 7 * 7 * 100 := by sorry
