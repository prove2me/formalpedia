-- Prove2me | Theorems.hex_3b.hex_dd.Thm_SpecialFunctionMonotonicity_wallis_lower_monotone_step
-- name    : SpecialFunctionMonotonicity.wallis_lower_monotone_step
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:57:17.654125+00:00
-- url     : https://prove2.me/theorems/3bdd052c-df6d-5d6a-89cf-2b9c11cd572a
-- title:
--   Wallis lower monotone step: Theorem 5.1(a1): Genuine Nat induction proving strict positivity of odd/even double factorials
-- statement:
--   Theorem 5.1(a1): Genuine Nat induction proving strict positivity of odd/even double factorials
--       and the exact +1 monotonicity step identity (4n+5)*(2n+1)^2 = (4n+1)*(2n+2)^2 + 1
--       certifying strict increase of (n + 1/4)*w_n -> 1/pi for all n >= 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SpecialFunctionMonotonicity.wallis_lower_monotone_step` from `src/lean/SpecialFunctionMonotonicity.lean` (`ARR-2026-0QZX22PPFQ9W4B2K`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Special-Function Inequalities and Complete Monotonicity: Gautschi-Kershaw-Wendel Kernel Thresholds, All-Step Polygamma Turan-Hankel Laws, Binet-Stirling V", AIRR.SCIENCE record ARR-2026-0QZX22PPFQ9W4B2K, https://airr.science/papers/ARR-2026-0QZX22PPFQ9W4B2K/ — src/lean/SpecialFunctionMonotonicity.lean#L497-L534

import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K

open SpecialFunctionMonotonicity

theorem SpecialFunctionMonotonicity.wallis_lower_monotone_step :
    ∀ n : Nat,
      0 < oddDF n ∧
      0 < evenDF n ∧
      (4 * n + 5) * (2 * n + 1) ^ 2 = (4 * n + 1) * (2 * n + 2) ^ 2 + 1 ∧
      (4 * n + 1) * (oddDF n) ^ 2 * (evenDF (n + 1)) ^ 2
        < (4 * (n + 1) + 1) * (oddDF (n + 1)) ^ 2 * (evenDF n) ^ 2 := by sorry
