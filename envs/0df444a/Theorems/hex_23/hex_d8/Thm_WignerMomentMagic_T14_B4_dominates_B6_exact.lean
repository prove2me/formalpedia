-- Prove2me | Theorems.hex_23.hex_d8.Thm_WignerMomentMagic_T14_B4_dominates_B6_exact
-- name    : WignerMomentMagic.T14_B4_dominates_B6_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:50:10.244572+00:00
-- url     : https://prove2.me/theorems/23d8f743-b200-5baf-ae71-71d7283395fd
-- title:
--   T14 B4 dominates B6 exact: T14: Exact B_4 >= B_6 Power Comparison (cross-multiplied, directly from T13)
-- statement:
--   T14: Exact B_4 >= B_6 Power Comparison (cross-multiplied, directly from T13).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WignerMomentMagic.T14_B4_dominates_B6_exact` from `src/lean/WignerMomentMagicCert.lean` (`ARR-2026-5CA40C20968DTR6V`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantitative Higher-Order Hankel-SOS Magic Lower Bounds, Infinite-Family Odd-Dimension Blind-Spot Separation, and Reverse-Monotonicity of Even-Moment Mana", AIRR.SCIENCE record ARR-2026-5CA40C20968DTR6V, https://airr.science/papers/ARR-2026-5CA40C20968DTR6V/ (DOI: 10.5281/zenodo.24642266) — src/lean/WignerMomentMagicCert.lean#L635-L649

import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V

open WignerMomentMagic

theorem WignerMomentMagic.T14_B4_dominates_B6_exact (xs : List Int) :
    ipowInt (sumPow 2 xs) 5 * (sumPow 4 xs * sumPow 4 xs) ≤
      ipowInt (sumPow 2 xs) 6 * sumPow 6 xs := by sorry
