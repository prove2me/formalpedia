-- Prove2me | Theorems.hex_17.hex_59.Thm_SpecialFunctionMonotonicity_digamma_pade_order6_error_exact
-- name    : SpecialFunctionMonotonicity.digamma_pade_order6_error_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:57:47.983096+00:00
-- url     : https://prove2.me/theorems/1759f174-8a2a-5401-a78d-c032e172777d
-- title:
--   Digamma pade order6 error exact: Theorem 6.1(b2): Exact rational arithmetic certifying the O(u^-6) error coefficient
-- statement:
--   Theorem 6.1(b2): Exact rational arithmetic certifying the O(u^-6) error coefficient
--       31/8064 - 49/38400 = 2071/806400 and step coefficient 6 * 2071/806400 = 2071/134400.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SpecialFunctionMonotonicity.digamma_pade_order6_error_exact` from `src/lean/SpecialFunctionMonotonicity.lean` (`ARR-2026-0QZX22PPFQ9W4B2K`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Special-Function Inequalities and Complete Monotonicity: Gautschi-Kershaw-Wendel Kernel Thresholds, All-Step Polygamma Turan-Hankel Laws, Binet-Stirling V", AIRR.SCIENCE record ARR-2026-0QZX22PPFQ9W4B2K, https://airr.science/papers/ARR-2026-0QZX22PPFQ9W4B2K/ — src/lean/SpecialFunctionMonotonicity.lean#L616-L621

import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K

open SpecialFunctionMonotonicity

theorem SpecialFunctionMonotonicity.digamma_pade_order6_error_exact :
    (31 * 38400 - 49 * 8064) * 806400 = 2071 * 8064 * 38400 ∧
    6 * 134400 = 806400 := by sorry
