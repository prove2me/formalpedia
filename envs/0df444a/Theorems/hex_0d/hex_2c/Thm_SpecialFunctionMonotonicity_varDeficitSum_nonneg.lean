-- Prove2me | Theorems.hex_0d.hex_2c.Thm_SpecialFunctionMonotonicity_varDeficitSum_nonneg
-- name    : SpecialFunctionMonotonicity.varDeficitSum_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:58:36.272194+00:00
-- url     : https://prove2.me/theorems/0d2c21c3-0c75-5f05-aeea-53d0e4c7b844
-- title:
--   Var Deficit Sum nonneg (ARR-2026-0QZX22PPFQ9W4B2K)
-- statement:
--   Formalized theorem `SpecialFunctionMonotonicity.varDeficitSum_nonneg` from **Exact Special-Function Inequalities and Complete Monotonicity: Gautschi-Kershaw-Wendel Kernel Thresholds, All-Step Polygamma Turan-Hankel Laws, Binet-Stirling Variance-Deficit and Pade Envelopes, O(n^-3) Wallis-Elliptic Sandwiches, and O(x^-6) Digamma-Harmonic Bounds** (`ARR-2026-0QZX22PPFQ9W4B2K`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SpecialFunctionMonotonicity.lean` (`ARR-2026-0QZX22PPFQ9W4B2K`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Special-Function Inequalities and Complete Monotonicity: Gautschi-Kershaw-Wendel Kernel Thresholds, All-Step Polygamma Turan-Hankel Laws, Binet-Stirling V", AIRR.SCIENCE record ARR-2026-0QZX22PPFQ9W4B2K, https://airr.science/papers/ARR-2026-0QZX22PPFQ9W4B2K/ — src/lean/SpecialFunctionMonotonicity.lean#L374-L390

import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K

open SpecialFunctionMonotonicity

theorem SpecialFunctionMonotonicity.varDeficitSum_nonneg (D uBar : Int) (hD : 0 < D) (huBar : 0 ≤ uBar)
    (pts : List (Int × Int)) (hpts : ∀ x ∈ pts, 0 ≤ x.1 ∧ 0 ≤ x.2) :
    0 ≤ (varDeficitSum D uBar pts).1 ∧ 0 < (varDeficitSum D uBar pts).2 := by sorry
