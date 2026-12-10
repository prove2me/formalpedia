-- Prove2me | Theorems.hex_42.hex_37.Thm_PhoenixPeakSensitivityV2_manski_avoided_load_sharp_bounds
-- name    : PhoenixPeakSensitivityV2.manski_avoided_load_sharp_bounds
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:43:20.99976+00:00
-- url     : https://prove2.me/theorems/4237fad8-3c53-5a38-9854-8d8d1a6136a3
-- title:
--   Manski avoided load sharp bounds: Theorem 11 (Sharp Manski Partial-Identification Interval Coupled to Discrete Trace Windows):
-- statement:
--   Theorem 11 (Sharp Manski Partial-Identification Interval Coupled to Discrete Trace Windows):
--       For any counterfactual sum `cf ∈ [refSum - epsLo, refSum + epsHi]` and any shifted window index
--       `idx ∈ [t0 - Δ, t0 + Δ]`, the causal avoided peak load `cf - windowSum p idx W` lies in
--       `[refSum - epsLo - windowMaxOverRadius p t0 W Δ, refSum + epsHi - windowMinOverRadius p t0 W Δ]`,
--       and BOTH endpoints are attained by actual `(cf, idx)` pairs in the identification set!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PhoenixPeakSensitivityV2.manski_avoided_load_sharp_bounds` from `src/lean/PhoenixPeakSensitivityV2.lean` (`ARR-2026-719P30AK2R9AGVKP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "How much power did an AI cluster draw at the grid peak? A two-date reconstruction of the Phoenix field trial", AIRR.SCIENCE record ARR-2026-719P30AK2R9AGVKP, https://airr.science/papers/ARR-2026-719P30AK2R9AGVKP/ (DOI: 10.5281/zenodo.24658564) — src/lean/PhoenixPeakSensitivityV2.lean#L402-L425

import Definitions.hex_bb.hex_55.Def_PhoenixPeakSensitivityV2_9AGVKP

open PhoenixPeakSensitivityV2

theorem PhoenixPeakSensitivityV2.manski_avoided_load_sharp_bounds (p : Nat → Int) (refSum epsLo epsHi : Int)
    (t0 W Δ : Nat) (helo : 0 ≤ epsLo) (hehi : 0 ≤ epsHi) :
    (∀ cf : Int, ∀ idx : Nat,
      refSum - epsLo ≤ cf → cf ≤ refSum + epsHi → t0 - Δ ≤ idx → idx ≤ t0 + Δ →
      refSum - epsLo - windowMaxOverRadius p t0 W Δ ≤ cf - windowSum p idx W ∧
      cf - windowSum p idx W ≤ refSum + epsHi - windowMinOverRadius p t0 W Δ) ∧
    (∃ cf : Int, ∃ idx : Nat,
      refSum - epsLo ≤ cf ∧ cf ≤ refSum + epsHi ∧ t0 - Δ ≤ idx ∧ idx ≤ t0 + Δ ∧
      cf - windowSum p idx W = refSum - epsLo - windowMaxOverRadius p t0 W Δ) ∧
    (∃ cf : Int, ∃ idx : Nat,
      refSum - epsLo ≤ cf ∧ cf ≤ refSum + epsHi ∧ t0 - Δ ≤ idx ∧ idx ≤ t0 + Δ ∧
      cf - windowSum p idx W = refSum + epsHi - windowMinOverRadius p t0 W Δ) := by sorry
