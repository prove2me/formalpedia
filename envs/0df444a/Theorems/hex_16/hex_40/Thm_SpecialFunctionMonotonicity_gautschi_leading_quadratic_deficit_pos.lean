-- Prove2me | Theorems.hex_16.hex_40.Thm_SpecialFunctionMonotonicity_gautschi_leading_quadratic_deficit_pos
-- name    : SpecialFunctionMonotonicity.gautschi_leading_quadratic_deficit_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:56:14.168013+00:00
-- url     : https://prove2.me/theorems/164021cd-7ef6-53a6-b4c0-982d14ae2400
-- title:
--   Gautschi leading quadratic deficit pos: Theorem 2.1(a3): Exact strict positivity and upper bound 0 < p*(d - p)*(2*d - p) < 2*d^3
-- statement:
--   Theorem 2.1(a3): Exact strict positivity and upper bound 0 < p*(d - p)*(2*d - p) < 2*d^3
--       for the cleared leading O(x^-2) Gautschi-Kershaw deficit coefficient s*(1-s)*(2-s)/24
--       across every s = p/d in (0, 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SpecialFunctionMonotonicity.gautschi_leading_quadratic_deficit_pos` from `src/lean/SpecialFunctionMonotonicity.lean` (`ARR-2026-0QZX22PPFQ9W4B2K`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Special-Function Inequalities and Complete Monotonicity: Gautschi-Kershaw-Wendel Kernel Thresholds, All-Step Polygamma Turan-Hankel Laws, Binet-Stirling V", AIRR.SCIENCE record ARR-2026-0QZX22PPFQ9W4B2K, https://airr.science/papers/ARR-2026-0QZX22PPFQ9W4B2K/ — src/lean/SpecialFunctionMonotonicity.lean#L99-L121

import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K

open SpecialFunctionMonotonicity

theorem SpecialFunctionMonotonicity.gautschi_leading_quadratic_deficit_pos (p d : Int) (hp : 0 < p) (hpd : p < d) :
    0 < p * (d - p) * (2 * d - p) ∧
    p * (d - p) * (2 * d - p) < 2 * d ^ 3 := by sorry
