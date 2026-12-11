-- Prove2me | Theorems.hex_3c.hex_05.Thm_WignerMomentMagic_T09_nonneg_dist_H1_psd
-- name    : WignerMomentMagic.T09_nonneg_dist_H1_psd
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:49:45.911254+00:00
-- url     : https://prove2.me/theorems/3c053df7-6808-5c91-a046-55a14e8f3641
-- title:
--   T09 nonneg dist H1 psd (ARR-2026-5CA40C20968DTR6V)
-- statement:
--   Formalized theorem `WignerMomentMagic.T09_nonneg_dist_H1_psd` from **Quantitative Higher-Order Hankel-SOS Magic Lower Bounds, Infinite-Family Odd-Dimension Blind-Spot Separation, and Reverse-Monotonicity of Even-Moment Mana** (`ARR-2026-5CA40C20968DTR6V`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/WignerMomentMagicCert.lean` (`ARR-2026-5CA40C20968DTR6V`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantitative Higher-Order Hankel-SOS Magic Lower Bounds, Infinite-Family Odd-Dimension Blind-Spot Separation, and Reverse-Monotonicity of Even-Moment Mana", AIRR.SCIENCE record ARR-2026-5CA40C20968DTR6V, https://airr.science/papers/ARR-2026-5CA40C20968DTR6V/ (DOI: 10.5281/zenodo.24642266) — src/lean/WignerMomentMagicCert.lean#L375-L390

import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V

open WignerMomentMagic

theorem WignerMomentMagic.T09_nonneg_dist_H1_psd (xs : List Int) (hxs : ∀ x ∈ xs, 0 ≤ x) :
    sumPow 2 xs * sumPow 2 xs ≤ sumPow 1 xs * sumPow 3 xs := by sorry
