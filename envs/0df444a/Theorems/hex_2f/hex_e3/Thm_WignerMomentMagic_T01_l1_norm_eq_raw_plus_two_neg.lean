-- Prove2me | Theorems.hex_2f.hex_e3.Thm_WignerMomentMagic_T01_l1_norm_eq_raw_plus_two_neg
-- name    : WignerMomentMagic.T01_l1_norm_eq_raw_plus_two_neg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:46:15.388924+00:00
-- url     : https://prove2.me/theorems/2fe3c66a-75f6-5273-b4ea-7b648767e8ca
-- title:
--   T01 l1 norm eq raw plus two neg: T01: Universal exact L1-norm / sum-negativity identity: sum |x| = sum x + 2 * sumNeg(xs)
-- statement:
--   T01: Universal exact L1-norm / sum-negativity identity: sum |x| = sum x + 2 * sumNeg(xs).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WignerMomentMagic.T01_l1_norm_eq_raw_plus_two_neg` from `src/lean/WignerMomentMagicCert.lean` (`ARR-2026-5CA40C20968DTR6V`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantitative Higher-Order Hankel-SOS Magic Lower Bounds, Infinite-Family Odd-Dimension Blind-Spot Separation, and Reverse-Monotonicity of Even-Moment Mana", AIRR.SCIENCE record ARR-2026-5CA40C20968DTR6V, https://airr.science/papers/ARR-2026-5CA40C20968DTR6V/ (DOI: 10.5281/zenodo.24642266) — src/lean/WignerMomentMagicCert.lean#L62-L71

import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V

open WignerMomentMagic

theorem WignerMomentMagic.T01_l1_norm_eq_raw_plus_two_neg (xs : List Int) :
    sumAbs xs = sumRaw xs + 2 * sumNeg xs := by sorry
