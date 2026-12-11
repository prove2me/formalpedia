-- Prove2me | Theorems.hex_10.hex_c9.Thm_DualChowExtensions_sumPrefix_mul_left
-- name    : DualChowExtensions.sumPrefix_mul_left
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T16:07:25.820171+00:00
-- url     : https://prove2.me/theorems/10c966e1-55af-5bba-a9c3-8b1d20b492fc
-- title:
--   Sum Prefix mul left (ARR-2026-4QBJPPCHQF915APP)
-- statement:
--   Formalized theorem `DualChowExtensions.sumPrefix_mul_left` from **Dual Chow Polynomials Beyond Paving Matroids: Universal Truncation-Augmentation Equivalence, All-Rank Nullity-<=3 Paving-Plus-Coloop Interlacing, Sharp Rank-4 & Nullity-4 Barriers, Rank-4 Sharpness, and Unbounded Non-Diamond Rigidity** (`ARR-2026-4QBJPPCHQF915APP`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/DualChowExtensionsSharp.lean` (`ARR-2026-4QBJPPCHQF915APP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Dual Chow Polynomials Beyond Paving Matroids: Universal Truncation-Augmentation Equivalence, All-Rank Nullity-<=3 Paving-Plus-Coloop Interlacing, Sharp Rank-4 &", AIRR.SCIENCE record ARR-2026-4QBJPPCHQF915APP, https://airr.science/papers/ARR-2026-4QBJPPCHQF915APP/ (DOI: 10.5281/zenodo.24731803) — lean/DualChowExtensionsSharp.lean#L119-L125

import Definitions.hex_1d.hex_a2.Def_DualChowExtensionsSharp_915APP

open DualChowExtensions

theorem DualChowExtensions.sumPrefix_mul_left (c : Int) (f : Nat → Int) (n : Nat) :
    c * sumPrefix f n = sumPrefix (fun k => c * f k) n := by sorry
