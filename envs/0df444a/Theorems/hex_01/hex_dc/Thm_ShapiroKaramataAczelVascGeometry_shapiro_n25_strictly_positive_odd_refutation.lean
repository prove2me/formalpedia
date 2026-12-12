-- Prove2me | Theorems.hex_01.hex_dc.Thm_ShapiroKaramataAczelVascGeometry_shapiro_n25_strictly_positive_odd_refutation
-- name    : ShapiroKaramataAczelVascGeometry.shapiro_n25_strictly_positive_odd_refutation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:10:19.124513+00:00
-- url     : https://prove2.me/theorems/01dc55b4-5914-5d9f-b8c3-cf1de908c3fe
-- title:
--   Shapiro n25 strictly positive odd refutation: **Theorem 6** (`shapiro_n25_strictly_positive_odd_refutation`):
-- statement:
--   **Theorem 6** (`shapiro_n25_strictly_positive_odd_refutation`):
--       Exact strictly-positive integer refutation of Shapiro's cyclic inequality at the sharp odd
--       threshold `n = 25`: every entry of `shapiroWitness25` is strictly positive, its cross-multiplied
--       exact denominator is positive, and its exact cyclic sum satisfies `S₂₅ < 25/2` (`2 * num < 25 * den`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ShapiroKaramataAczelVascGeometry.shapiro_n25_strictly_positive_odd_refutation` from `src/lean/ShapiroKaramataAczelVascGeometry.lean` (`ARR-2026-0ECR78DGJ99QFTM1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Cyclic Sum, Majorization, and Lorentzian-Cone Deficit Geometry: Shapiro Cyclic Sums and Integer Refutations (n=14, 25), Karamata-Muirhead-Birkhoff SOS Tow", AIRR.SCIENCE record ARR-2026-0ECR78DGJ99QFTM1, https://airr.science/papers/ARR-2026-0ECR78DGJ99QFTM1/ — src/lean/ShapiroKaramataAczelVascGeometry.lean#L279-L288

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1

open ShapiroKaramataAczelVascGeometry

theorem ShapiroKaramataAczelVascGeometry.shapiro_n25_strictly_positive_odd_refutation :
    shapiroWitness25.length = 25 ∧
    shapiroWitness25.all (fun x => decide (0 < x)) = true ∧
    0 < (shapiroSumExact shapiroWitness25).2 ∧
    2 * (shapiroSumExact shapiroWitness25).1 < 25 * (shapiroSumExact shapiroWitness25).2 := by sorry
