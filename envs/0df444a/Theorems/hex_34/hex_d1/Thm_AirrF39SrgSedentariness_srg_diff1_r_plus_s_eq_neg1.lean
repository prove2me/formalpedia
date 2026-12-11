-- Prove2me | Theorems.hex_34.hex_d1.Thm_AirrF39SrgSedentariness_srg_diff1_r_plus_s_eq_neg1
-- name    : AirrF39SrgSedentariness.srg_diff1_r_plus_s_eq_neg1
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T08:30:32.488664+00:00
-- url     : https://prove2.me/theorems/34d14b9e-b1c4-5cd3-a18f-a13fd83c29b5
-- title:
--   Srg diff1 r plus s eq neg1: Complement duality forces `r + s = -1` uniquely for every primitive integral SRG with `|f - g| = 1`
-- statement:
--   Complement duality forces `r + s = -1` uniquely for every primitive integral SRG with `|f - g| = 1`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `AirrF39SrgSedentariness.srg_diff1_r_plus_s_eq_neg1` from `src/lean/SrgSedentarinessCore.lean` (`ARR-2026-0TA2AHZ1PZ82691G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Classification of Vertex Sedentariness for Strongly Regular Graphs via Monic-Trinomial Algebraic Integers and Exact Spectral Lower Bounds", AIRR.SCIENCE record ARR-2026-0TA2AHZ1PZ82691G, https://airr.science/papers/ARR-2026-0TA2AHZ1PZ82691G/ (DOI: 10.5281/zenodo.24731622) — src/lean/SrgSedentarinessCore.lean#L193-L213

import Definitions.hex_37.hex_29.Def_SrgSedentarinessCore_82691G

open AirrF39SrgSedentariness

theorem AirrF39SrgSedentariness.srg_diff1_r_plus_s_eq_neg1 (n k f g r s : Int)
    (hk2 : k ≥ 2) (hkbar2 : n - 1 - k ≥ 2)
    (hr1 : r ≥ 1) (hs2 : s ≤ -2) (hrk : r < k) (hs_bar : -1 - s < n - 1 - k)
    (hsum : f + g = n - 1) (htr : f * r + g * s = -k)
    (hdiff : f - g = 1 ∨ f - g = -1) :
    r + s = -1 := by sorry
