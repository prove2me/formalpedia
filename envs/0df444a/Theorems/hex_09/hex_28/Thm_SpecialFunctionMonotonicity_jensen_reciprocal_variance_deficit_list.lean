-- Prove2me | Theorems.hex_09.hex_28.Thm_SpecialFunctionMonotonicity_jensen_reciprocal_variance_deficit_list
-- name    : SpecialFunctionMonotonicity.jensen_reciprocal_variance_deficit_list
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:59:06.59496+00:00
-- url     : https://prove2.me/theorems/0928fe3b-794f-5a9d-a66a-af3cd2e2f84b
-- title:
--   Jensen reciprocal variance deficit list: Theorem 4.1(a1): Genuine structural list induction proving the exact sum-of-squares
-- statement:
--   Theorem 4.1(a1): Genuine structural list induction proving the exact sum-of-squares
--       Jensen reciprocal variance-deficit identity and strict nonnegativity:
--       whenever sum(p_i * u_i) = sum(p_i) * uBar,
--         sum(p_i / (1 + u_i/D)) - sum(p_i) / (1 + uBar/D)
--           = (1 / (1 + uBar/D)^2) * sum(p_i * (u_i/D - uBar/D)^2 / (1 + u_i/D)) >= 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SpecialFunctionMonotonicity.jensen_reciprocal_variance_deficit_list` from `src/lean/SpecialFunctionMonotonicity.lean` (`ARR-2026-0QZX22PPFQ9W4B2K`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Special-Function Inequalities and Complete Monotonicity: Gautschi-Kershaw-Wendel Kernel Thresholds, All-Step Polygamma Turan-Hankel Laws, Binet-Stirling V", AIRR.SCIENCE record ARR-2026-0QZX22PPFQ9W4B2K, https://airr.science/papers/ARR-2026-0QZX22PPFQ9W4B2K/ — src/lean/SpecialFunctionMonotonicity.lean#L392-L411

import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K

open SpecialFunctionMonotonicity

theorem SpecialFunctionMonotonicity.jensen_reciprocal_variance_deficit_list
    (D uBar : Int) (hD : 0 < D) (huBar : 0 ≤ uBar)
    (pts : List (Int × Int))
    (hpts : ∀ x ∈ pts, 0 ≤ x.1 ∧ 0 ≤ x.2)
    (hmean : sumPU pts = sumP pts * uBar) :
    let R := recipSum D pts
    let V := varDeficitSum D uBar pts
    (R.1 * (D + uBar) - sumP pts * D * R.2) * ((D + uBar) * V.2)
      = V.1 * ((D + uBar) ^ 2 * R.2) ∧
    0 ≤ V.1 ∧ 0 < V.2 := by sorry
