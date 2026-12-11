-- Prove2me | Theorems.hex_2f.hex_02.Thm_DualChowExtensions_sumPrefix_linear_comb
-- name    : DualChowExtensions.sumPrefix_linear_comb
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T16:07:33.799618+00:00
-- url     : https://prove2.me/theorems/2f02ea47-cc37-59e5-bf8d-6313fcd5f08d
-- title:
--   Sum Prefix linear comb (ARR-2026-4QBJPPCHQF915APP)
-- statement:
--   Formalized theorem `DualChowExtensions.sumPrefix_linear_comb` from **Dual Chow Polynomials Beyond Paving Matroids: Universal Truncation-Augmentation Equivalence, All-Rank Nullity-<=3 Paving-Plus-Coloop Interlacing, Sharp Rank-4 & Nullity-4 Barriers, Rank-4 Sharpness, and Unbounded Non-Diamond Rigidity** (`ARR-2026-4QBJPPCHQF915APP`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/DualChowExtensionsSharp.lean` (`ARR-2026-4QBJPPCHQF915APP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Dual Chow Polynomials Beyond Paving Matroids: Universal Truncation-Augmentation Equivalence, All-Rank Nullity-<=3 Paving-Plus-Coloop Interlacing, Sharp Rank-4 &", AIRR.SCIENCE record ARR-2026-4QBJPPCHQF915APP, https://airr.science/papers/ARR-2026-4QBJPPCHQF915APP/ (DOI: 10.5281/zenodo.24731803) — lean/DualChowExtensionsSharp.lean#L127-L138

import Definitions.hex_1d.hex_a2.Def_DualChowExtensionsSharp_915APP

open DualChowExtensions

theorem DualChowExtensions.sumPrefix_linear_comb (a b : Int) (f g : Nat → Int) (n : Nat) :
    a * sumPrefix f n + b * sumPrefix g n = sumPrefix (fun k => a * f k + b * g k) n := by sorry
