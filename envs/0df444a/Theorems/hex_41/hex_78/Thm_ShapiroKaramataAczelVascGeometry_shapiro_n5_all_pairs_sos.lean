-- Prove2me | Theorems.hex_41.hex_78.Thm_ShapiroKaramataAczelVascGeometry_shapiro_n5_all_pairs_sos
-- name    : ShapiroKaramataAczelVascGeometry.shapiro_n5_all_pairs_sos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:11:08.961796+00:00
-- url     : https://prove2.me/theorems/4178936e-661f-599d-87d1-6d35cb98a9d4
-- title:
--   Shapiro n5 all pairs sos: **Theorem 3** (`shapiro_n5_all_pairs_sos`):
-- statement:
--   **Theorem 3** (`shapiro_n5_all_pairs_sos`):
--       Exact 10-square all-pairs SOS certifying Shapiro's cyclic inequality for `n = 5`:
--       `4*(x₁+x₂+x₃+x₄+x₅)^2 - 10*(x₁*(x₂+x₃) + x₂*(x₃+x₄) + x₃*(x₄+x₅) + x₄*(x₅+x₁) + x₅*(x₁+x₂))
--        = ∑_{1 ≤ i < j ≤ 5} (x_i - x_j)^2 ≥ 0`,
--       with exact biconditional equality iff `x₁ = x₂ ∧ x₂ = x₃ ∧ x₃ = x₄ ∧ x₄ = x₅`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ShapiroKaramataAczelVascGeometry.shapiro_n5_all_pairs_sos` from `src/lean/ShapiroKaramataAczelVascGeometry.lean` (`ARR-2026-0ECR78DGJ99QFTM1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Cyclic Sum, Majorization, and Lorentzian-Cone Deficit Geometry: Shapiro Cyclic Sums and Integer Refutations (n=14, 25), Karamata-Muirhead-Birkhoff SOS Tow", AIRR.SCIENCE record ARR-2026-0ECR78DGJ99QFTM1, https://airr.science/papers/ARR-2026-0ECR78DGJ99QFTM1/ — src/lean/ShapiroKaramataAczelVascGeometry.lean#L177-L210

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1

open ShapiroKaramataAczelVascGeometry

theorem ShapiroKaramataAczelVascGeometry.shapiro_n5_all_pairs_sos (x₁ x₂ x₃ x₄ x₅ : Int) :
    let S := x₁ + x₂ + x₃ + x₄ + x₅;
    let Q := x₁ * (x₂ + x₃) + x₂ * (x₃ + x₄) + x₃ * (x₄ + x₅) + x₄ * (x₅ + x₁) + x₅ * (x₁ + x₂);
    let pairs := (x₁ - x₂) ^ 2 + (x₁ - x₃) ^ 2 + (x₁ - x₄) ^ 2 + (x₁ - x₅) ^ 2
        + (x₂ - x₃) ^ 2 + (x₂ - x₄) ^ 2 + (x₂ - x₅) ^ 2
        + (x₃ - x₄) ^ 2 + (x₃ - x₅) ^ 2 + (x₄ - x₅) ^ 2;
    4 * S ^ 2 - 10 * Q = pairs ∧
    10 * Q ≤ 4 * S ^ 2 ∧
    (4 * S ^ 2 = 10 * Q ↔ x₁ = x₂ ∧ x₂ = x₃ ∧ x₃ = x₄ ∧ x₄ = x₅) := by sorry
