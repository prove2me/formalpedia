-- Prove2me | Theorems.hex_21.hex_c3.Thm_MagneticSquareEnergy_thm3_vector_chromatic_elphick_wocjan_equivalence
-- name    : MagneticSquareEnergy.thm3_vector_chromatic_elphick_wocjan_equivalence
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T06:34:07.184032+00:00
-- url     : https://prove2.me/theorems/21c36f5e-436f-531f-8fe9-69abdd267580
-- title:
--   Thm3 vector chromatic elphick wocjan equivalence: Theorem 3 (Weighted Strict Vector-Chromatic / Elphick-Wocjan Equivalence)
-- statement:
--   Theorem 3 (Weighted Strict Vector-Chromatic / Elphick-Wocjan Equivalence).
--     For integers `sp, sm >= 0` with `sp + sm > 0` and rational `t = p / q > 0` (`p, q > 0`):
--     `p * sp <= (sp + sm) * (p - q)` iff `q * (sp + sm) <= p * sm`, i.e., `1 + sp/sm <= p/q`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MagneticSquareEnergy.thm3_vector_chromatic_elphick_wocjan_equivalence` from `src/lean/MagneticSquareEnergyCore.lean` (`ARR-2026-79FFJPHXJX8QER27`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quaternionic Doubly Nonnegative Lifting, Weighted Vector-Chromatic Square-Energy Laws, and Real-vs-Complex Frustration Separation", AIRR.SCIENCE record ARR-2026-79FFJPHXJX8QER27, https://airr.science/papers/ARR-2026-79FFJPHXJX8QER27/ (DOI: 10.5281/zenodo.24731665) â€” src/lean/MagneticSquareEnergyCore.lean#L129-L143

import Definitions.hex_13.hex_55.Def_MagneticSquareEnergyCore_8QER27

open MagneticSquareEnergy MagneticSquareEnergy.ZQuat

theorem MagneticSquareEnergy.thm3_vector_chromatic_elphick_wocjan_equivalence (sp sm p q : Int) :
    (p * sp ≤ (sp + sm) * (p - q)) ↔ (q * (sp + sm) ≤ p * sm) := by sorry
