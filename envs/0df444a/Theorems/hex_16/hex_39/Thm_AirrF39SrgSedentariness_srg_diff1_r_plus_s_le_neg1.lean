-- Prove2me | Theorems.hex_16.hex_39.Thm_AirrF39SrgSedentariness_srg_diff1_r_plus_s_le_neg1
-- name    : AirrF39SrgSedentariness.srg_diff1_r_plus_s_le_neg1
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T08:30:14.821106+00:00
-- url     : https://prove2.me/theorems/16396bf6-e535-5bd7-89ce-702f2694e53b
-- title:
--   Srg diff1 r plus s le neg1: One-sided bound: for any primitive integral SRG with `|f - g| = 1`, `r + s <= -1`
-- statement:
--   One-sided bound: for any primitive integral SRG with `|f - g| = 1`, `r + s <= -1`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `AirrF39SrgSedentariness.srg_diff1_r_plus_s_le_neg1` from `src/lean/SrgSedentarinessCore.lean` (`ARR-2026-0TA2AHZ1PZ82691G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Classification of Vertex Sedentariness for Strongly Regular Graphs via Monic-Trinomial Algebraic Integers and Exact Spectral Lower Bounds", AIRR.SCIENCE record ARR-2026-0TA2AHZ1PZ82691G, https://airr.science/papers/ARR-2026-0TA2AHZ1PZ82691G/ (DOI: 10.5281/zenodo.24731622) — src/lean/SrgSedentarinessCore.lean#L171-L191

import Definitions.hex_37.hex_29.Def_SrgSedentarinessCore_82691G

open AirrF39SrgSedentariness

theorem AirrF39SrgSedentariness.srg_diff1_r_plus_s_le_neg1 (n k f g r s : Int)
    (hk2 : k ≥ 2) (hn4 : n ≥ 4) (hr0 : r ≥ 1) (hs0 : s ≤ -1) (hrk : r < k) (hrs_ub : r - s ≤ n - 1)
    (hsum : f + g = n - 1) (htr : f * r + g * s = -k)
    (hdiff : f - g = 1 ∨ f - g = -1) :
    r + s ≤ -1 := by sorry
