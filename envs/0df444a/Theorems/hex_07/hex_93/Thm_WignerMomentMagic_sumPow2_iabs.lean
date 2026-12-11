-- Prove2me | Theorems.hex_07.hex_93.Thm_WignerMomentMagic_sumPow2_iabs
-- name    : WignerMomentMagic.sumPow2_iabs
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:47:34.455325+00:00
-- url     : https://prove2.me/theorems/07938830-c3ca-5af5-bfec-3324ffe28e4c
-- title:
--   Sum Pow2 iabs (ARR-2026-5CA40C20968DTR6V)
-- statement:
--   Formalized theorem `WignerMomentMagic.sumPow2_iabs` from **Quantitative Higher-Order Hankel-SOS Magic Lower Bounds, Infinite-Family Odd-Dimension Blind-Spot Separation, and Reverse-Monotonicity of Even-Moment Mana** (`ARR-2026-5CA40C20968DTR6V`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/WignerMomentMagicCert.lean` (`ARR-2026-5CA40C20968DTR6V`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantitative Higher-Order Hankel-SOS Magic Lower Bounds, Infinite-Family Odd-Dimension Blind-Spot Separation, and Reverse-Monotonicity of Even-Moment Mana", AIRR.SCIENCE record ARR-2026-5CA40C20968DTR6V, https://airr.science/papers/ARR-2026-5CA40C20968DTR6V/ (DOI: 10.5281/zenodo.24642266) — src/lean/WignerMomentMagicCert.lean#L494-L501

import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V

open WignerMomentMagic

theorem WignerMomentMagic.sumPow2_iabs (xs : List Int) : sumPow 2 (xs.map iabs) = sumPow 2 xs := by sorry
