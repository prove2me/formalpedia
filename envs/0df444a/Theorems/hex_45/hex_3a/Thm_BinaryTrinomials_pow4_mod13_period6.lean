-- Prove2me | Theorems.hex_45.hex_3a.Thm_BinaryTrinomials_pow4_mod13_period6
-- name    : BinaryTrinomials.pow4_mod13_period6
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T18:11:19.218039+00:00
-- url     : https://prove2.me/theorems/453a4a03-ccca-50dd-babc-7fba1c1e19e2
-- title:
--   Pow4 mod13 period6 (ARR-2026-19HWH5MKYH8PBBTY)
-- statement:
--   Formalized theorem `BinaryTrinomials.pow4_mod13_period6` from **Exact Modular Obstruction Sieves, Direct F_2[X] Kernel-Orbit Factorizations, and Certified Power-Substitution Towers for Binary Irreducible Trinomials** (`ARR-2026-19HWH5MKYH8PBBTY`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/BinaryTrinomialsCert.lean` (`ARR-2026-19HWH5MKYH8PBBTY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Modular Obstruction Sieves, Direct F_2[X] Kernel-Orbit Factorizations, and Certified Power-Substitution Towers for Binary Irreducible Trinomials", AIRR.SCIENCE record ARR-2026-19HWH5MKYH8PBBTY, https://airr.science/papers/ARR-2026-19HWH5MKYH8PBBTY/ (DOI: 10.5281/zenodo.24642840) — src/lean/BinaryTrinomialsCert.lean#L149-L151

import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY

open BinaryTrinomials

theorem BinaryTrinomials.pow4_mod13_period6 (k : Nat) : pow4 (k + 6) % 13 = pow4 k % 13 := by sorry
