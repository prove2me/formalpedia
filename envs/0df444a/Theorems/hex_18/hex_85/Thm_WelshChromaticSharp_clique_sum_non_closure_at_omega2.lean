-- Prove2me | Theorems.hex_18.hex_85.Thm_WelshChromaticSharp_clique_sum_non_closure_at_omega2
-- name    : WelshChromaticSharp.clique_sum_non_closure_at_omega2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:04:22.555074+00:00
-- url     : https://prove2.me/theorems/1885f164-b981-5250-915a-e59203468289
-- title:
--   Clique sum non closure at omega2: Headline Theorem 11: Exact non-closure barrier at ω = 2 (x = 21/10):
-- statement:
--   Headline Theorem 11: Exact non-closure barrier at ω = 2 (x = 21/10):
--     Although C_5, K_{2,3}, and K_{3,4} each satisfy Problem 6 individually AND their 2-reduced
--     factors satisfy Δ_Q(x) > 0 on [2, ∞), their 0-sums, 1-sums, and 2-sums ALL fail Problem 6
--     at x = 21/10 because Q_G(11/10) < 0:
--       - C_5 ⊔ C_5 (0-sum) fails at 21/10;
--       - C_5 ⊕_{K_1} C_5 (1-sum) fails at 21/10;
--       - B_2(5) = C_5 ⊕_{K_2} C_5 (2-sum) fails at 21/10;
--       - K_{2,3} ⊕_{K_2} K_{2,3} (2-sum) fails at 21/10;
--       - K_{3,4} ⊕_{K_2} K_{3,4} (2-sum) fails at 21/10.
--     Hence the threshold x ≥ max(ω(G), 3) in the positive W_2^+ closure theorem is sharp.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WelshChromaticSharp.clique_sum_non_closure_at_omega2` from `lean/WelshChromaticSharp.lean` (`ARR-2026-28RSMA452B9F4V5T`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Golden-Ratio Cycle Threshold phi^2, Complete Generalized-Wheel Classification (C_6 + K_8 Phase Transition), Sharp Two-Sided Clique-Sum Closure, C_4-Books, and E", AIRR.SCIENCE record ARR-2026-28RSMA452B9F4V5T, https://airr.science/papers/ARR-2026-28RSMA452B9F4V5T/ (DOI: 10.5281/zenodo.24731708) — lean/WelshChromaticSharp.lean#L3414-L3432

import Definitions.hex_66.hex_96.Def_WelshChromaticSharp_9F4V5T

open WelshChromaticSharp

theorem WelshChromaticSharp.clique_sum_non_closure_at_omega2 :
    selfCliqueSumFail10 pC5_10 0 21 = true ∧
    selfCliqueSumFail10 pC5_10 1 21 = true ∧
    selfCliqueSumFail10 pC5_10 2 21 = true ∧
    selfCliqueSumFail10 pK23_10 2 21 = true ∧
    selfCliqueSumFail10 pK34_10 2 21 = true := by sorry
