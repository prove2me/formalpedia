-- Prove2me | Theorems.hex_46.hex_47.Thm_SpecialFunctionMonotonicity_polygamma_turan_spread_identity
-- name    : SpecialFunctionMonotonicity.polygamma_turan_spread_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:58:12.403824+00:00
-- url     : https://prove2.me/theorems/4647bb11-420a-51d3-835d-9a30a8ee5649
-- title:
--   Polygamma turan spread identity: Theorem 3.1(a1): Exact factorial-spread law for the all-step (m, k) polygamma CM thresholds:
-- statement:
--   Theorem 3.1(a1): Exact factorial-spread law for the all-step (m, k) polygamma CM thresholds:
--       c0(m, k) / c_inf(m, k) = (m + k)^2 / (m * (m + 2*k)) > 1 with exact excess k^2/(m*(m+2*k))
--       for every m >= 1 and every k >= 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SpecialFunctionMonotonicity.polygamma_turan_spread_identity` from `src/lean/SpecialFunctionMonotonicity.lean` (`ARR-2026-0QZX22PPFQ9W4B2K`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Special-Function Inequalities and Complete Monotonicity: Gautschi-Kershaw-Wendel Kernel Thresholds, All-Step Polygamma Turan-Hankel Laws, Binet-Stirling V", AIRR.SCIENCE record ARR-2026-0QZX22PPFQ9W4B2K, https://airr.science/papers/ARR-2026-0QZX22PPFQ9W4B2K/ — src/lean/SpecialFunctionMonotonicity.lean#L165-L185

import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K

open SpecialFunctionMonotonicity

theorem SpecialFunctionMonotonicity.polygamma_turan_spread_identity (m k : Nat) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (fact (m + k)) ^ 2 * fact (m - 1) * fact (m + 2 * k - 1) * (m * (m + 2 * k))
      = (fact (m + k - 1)) ^ 2 * fact m * fact (m + 2 * k) * (m + k) ^ 2 ∧
    m * (m + 2 * k) + k ^ 2 = (m + k) ^ 2 ∧
    m * (m + 2 * k) < (m + k) ^ 2 := by sorry
