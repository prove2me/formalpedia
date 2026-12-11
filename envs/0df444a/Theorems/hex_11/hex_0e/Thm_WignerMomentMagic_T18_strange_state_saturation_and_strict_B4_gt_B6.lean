-- Prove2me | Theorems.hex_11.hex_0e.Thm_WignerMomentMagic_T18_strange_state_saturation_and_strict_B4_gt_B6
-- name    : WignerMomentMagic.T18_strange_state_saturation_and_strict_B4_gt_B6
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:48:28.832565+00:00
-- url     : https://prove2.me/theorems/110e3664-ad53-58d1-8611-173292a762b2
-- title:
--   T18 strange state saturation and strict B4 gt B6 (ARR-2026-5CA40C20968DTR6V)
-- statement:
--   Formalized theorem `WignerMomentMagic.T18_strange_state_saturation_and_strict_B4_gt_B6` from **Quantitative Higher-Order Hankel-SOS Magic Lower Bounds, Infinite-Family Odd-Dimension Blind-Spot Separation, and Reverse-Monotonicity of Even-Moment Mana** (`ARR-2026-5CA40C20968DTR6V`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/WignerMomentMagicCert.lean` (`ARR-2026-5CA40C20968DTR6V`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantitative Higher-Order Hankel-SOS Magic Lower Bounds, Infinite-Family Odd-Dimension Blind-Spot Separation, and Reverse-Monotonicity of Even-Moment Mana", AIRR.SCIENCE record ARR-2026-5CA40C20968DTR6V, https://airr.science/papers/ARR-2026-5CA40C20968DTR6V/ (DOI: 10.5281/zenodo.24642266) — src/lean/WignerMomentMagicCert.lean#L689-L695

import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V

open WignerMomentMagic

theorem WignerMomentMagic.T18_strange_state_saturation_and_strict_B4_gt_B6 :
    sumRaw strange_d3 = 18 ∧
    sumNeg strange_d3 = 6 ∧
    sumPow 3 strange_d3 = 0 ∧
    sumXPolySq [-3, 1] strange_d3 + 81 * sumNeg strange_d3 = 0 ∧
    sumPow 4 strange_d3 * sumPow 4 strange_d3 < sumPow 2 strange_d3 * sumPow 6 strange_d3 := by sorry
