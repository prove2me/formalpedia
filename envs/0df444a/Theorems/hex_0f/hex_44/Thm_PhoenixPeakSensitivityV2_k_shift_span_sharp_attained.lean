-- Prove2me | Theorems.hex_0f.hex_44.Thm_PhoenixPeakSensitivityV2_k_shift_span_sharp_attained
-- name    : PhoenixPeakSensitivityV2.k_shift_span_sharp_attained
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:43:47.898759+00:00
-- url     : https://prove2.me/theorems/0f44746a-143c-54b1-a78d-a9095006fd0c
-- title:
--   K shift span sharp attained: Theorem 4b (Strict Sharpness / Attainment of `k`-Step Shift Bound for `k <= W`):
-- statement:
--   Theorem 4b (Strict Sharpness / Attainment of `k`-Step Shift Bound for `k <= W`):
--       For EVERY `lo <= hi`, `t`, and `k <= W`, there exists a step trace `p` bounded in `[lo, hi]`
--       attaining exact equality `|windowSum p (t + k) W - windowSum p t W| = k * (hi - lo)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PhoenixPeakSensitivityV2.k_shift_span_sharp_attained` from `src/lean/PhoenixPeakSensitivityV2.lean` (`ARR-2026-719P30AK2R9AGVKP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "How much power did an AI cluster draw at the grid peak? A two-date reconstruction of the Phoenix field trial", AIRR.SCIENCE record ARR-2026-719P30AK2R9AGVKP, https://airr.science/papers/ARR-2026-719P30AK2R9AGVKP/ (DOI: 10.5281/zenodo.24658564) — src/lean/PhoenixPeakSensitivityV2.lean#L163-L189

import Definitions.hex_bb.hex_55.Def_PhoenixPeakSensitivityV2_9AGVKP

open PhoenixPeakSensitivityV2

theorem PhoenixPeakSensitivityV2.k_shift_span_sharp_attained (lo hi : Int) (hle : lo ≤ hi) (t W k : Nat) (hk : k ≤ W) :
    ∃ p : Nat → Int, (∀ i, lo ≤ p i ∧ p i ≤ hi) ∧
      iabs (windowSum p (t + k) W - windowSum p t W) = (k : Int) * (hi - lo) := by sorry
