-- Prove2me | Theorems.hex_41.hex_b9.Thm_WignerMomentMagic_T05_deg1_negative_interval_max
-- name    : WignerMomentMagic.T05_deg1_negative_interval_max
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:46:41.208267+00:00
-- url     : https://prove2.me/theorems/41b93e44-c45a-56a0-bd2d-70881a89e857
-- title:
--   T05 deg1 negative interval max: T05: Exact bounding of linear polynomial (-l + x)^2 <= (l + R)^2 on -R <= x <= 0 (for l >= 0, R >= 0)
-- statement:
--   T05: Exact bounding of linear polynomial (-l + x)^2 <= (l + R)^2 on -R <= x <= 0 (for l >= 0, R >= 0).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WignerMomentMagic.T05_deg1_negative_interval_max` from `src/lean/WignerMomentMagicCert.lean` (`ARR-2026-5CA40C20968DTR6V`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantitative Higher-Order Hankel-SOS Magic Lower Bounds, Infinite-Family Odd-Dimension Blind-Spot Separation, and Reverse-Monotonicity of Even-Moment Mana", AIRR.SCIENCE record ARR-2026-5CA40C20968DTR6V, https://airr.science/papers/ARR-2026-5CA40C20968DTR6V/ (DOI: 10.5281/zenodo.24642266) — src/lean/WignerMomentMagicCert.lean#L148-L159

import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V

open WignerMomentMagic

theorem WignerMomentMagic.T05_deg1_negative_interval_max (l R x : Int) (hl : 0 ≤ l) (hR : -R ≤ x) (hx : x ≤ 0) :
    evalPoly [-l, 1] x * evalPoly [-l, 1] x ≤ (l + R) * (l + R) := by sorry
