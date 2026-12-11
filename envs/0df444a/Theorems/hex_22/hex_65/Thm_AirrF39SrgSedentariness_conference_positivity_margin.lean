-- Prove2me | Theorems.hex_22.hex_65.Thm_AirrF39SrgSedentariness_conference_positivity_margin
-- name    : AirrF39SrgSedentariness.conference_positivity_margin
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T08:28:32.716239+00:00
-- url     : https://prove2.me/theorems/22650abb-94d5-5d8b-9b6f-2a7cb1c66f8c
-- title:
--   Conference positivity margin: For every integral conference graph (`n = m^2`, `m >= 3` odd), `m^2 - 1 >= 2 * m + 2`,
-- statement:
--   For every integral conference graph (`n = m^2`, `m >= 3` odd), `m^2 - 1 >= 2 * m + 2`,
--       driving the exact closed-form identity `sigma(X) = 1 / n`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `AirrF39SrgSedentariness.conference_positivity_margin` from `src/lean/SrgSedentarinessCore.lean` (`ARR-2026-0TA2AHZ1PZ82691G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Classification of Vertex Sedentariness for Strongly Regular Graphs via Monic-Trinomial Algebraic Integers and Exact Spectral Lower Bounds", AIRR.SCIENCE record ARR-2026-0TA2AHZ1PZ82691G, https://airr.science/papers/ARR-2026-0TA2AHZ1PZ82691G/ (DOI: 10.5281/zenodo.24731622) — src/lean/SrgSedentarinessCore.lean#L333-L338

import Definitions.hex_37.hex_29.Def_SrgSedentarinessCore_82691G

open AirrF39SrgSedentariness

theorem AirrF39SrgSedentariness.conference_positivity_margin (m : Nat) (hm : m ≥ 3) :
    m * m ≥ 2 * m + 3 := by sorry
