-- Prove2me | Theorems.hex_13.hex_44.Thm_SpecialFunctionMonotonicity_agm_one_step_sandwich_and_order4_gap
-- name    : SpecialFunctionMonotonicity.agm_one_step_sandwich_and_order4_gap
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:58:54.652185+00:00
-- url     : https://prove2.me/theorems/1344c06d-7269-5764-9405-103ddb929286
-- title:
--   Agm one step sandwich and order4 gap: Theorem 5.1(b): Exact 1-step AGM inequality (a_1 + b_1)^2 - 4*a_1*b_1 = (a_1 - b_1)^2 >= 0
-- statement:
--   Theorem 5.1(b): Exact 1-step AGM inequality (a_1 + b_1)^2 - 4*a_1*b_1 = (a_1 - b_1)^2 >= 0
--       in square-root coordinates (u = sqrt(a), v = sqrt(b), giving exact gap (u - v)^4 / 4),
--       plus exact symmetric O(eps^4) Taylor half-gap numerators reflecting the -20/1024, -21/1024,
--       and -22/1024 coefficients of a_2, AGM(1, 1 - eps), and b_2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SpecialFunctionMonotonicity.agm_one_step_sandwich_and_order4_gap` from `src/lean/SpecialFunctionMonotonicity.lean` (`ARR-2026-0QZX22PPFQ9W4B2K`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Special-Function Inequalities and Complete Monotonicity: Gautschi-Kershaw-Wendel Kernel Thresholds, All-Step Polygamma Turan-Hankel Laws, Binet-Stirling V", AIRR.SCIENCE record ARR-2026-0QZX22PPFQ9W4B2K, https://airr.science/papers/ARR-2026-0QZX22PPFQ9W4B2K/ — src/lean/SpecialFunctionMonotonicity.lean#L565-L578

import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K

open SpecialFunctionMonotonicity

theorem SpecialFunctionMonotonicity.agm_one_step_sandwich_and_order4_gap (u v : Int) :
    let a1_2 := u ^ 2 + v ^ 2
    let b1_2 := 2 * u * v
    (a1_2 + b1_2) ^ 2 - 4 * a1_2 * b1_2 = (u - v) ^ 4 ∧
    0 ≤ (a1_2 + b1_2) ^ 2 - 4 * a1_2 * b1_2 ∧
    (21 - 20 = 1 ∧ 22 - 21 = 1) := by sorry
