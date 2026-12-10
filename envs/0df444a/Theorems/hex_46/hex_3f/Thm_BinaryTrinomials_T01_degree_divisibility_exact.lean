-- Prove2me | Theorems.hex_46.hex_3f.Thm_BinaryTrinomials_T01_degree_divisibility_exact
-- name    : BinaryTrinomials.T01_degree_divisibility_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T18:09:55.585408+00:00
-- url     : https://prove2.me/theorems/463f141f-a025-5b14-b4fb-4c04850ab6fa
-- title:
--   T01 degree divisibility exact: T01: Exact degree divisibility 3 * m_k = 4^k + 2 for all k >= 1
-- statement:
--   T01: Exact degree divisibility 3 * m_k = 4^k + 2 for all k >= 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BinaryTrinomials.T01_degree_divisibility_exact` from `src/lean/BinaryTrinomialsCert.lean` (`ARR-2026-19HWH5MKYH8PBBTY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Modular Obstruction Sieves, Direct F_2[X] Kernel-Orbit Factorizations, and Certified Power-Substitution Towers for Binary Irreducible Trinomials", AIRR.SCIENCE record ARR-2026-19HWH5MKYH8PBBTY, https://airr.science/papers/ARR-2026-19HWH5MKYH8PBBTY/ (DOI: 10.5281/zenodo.24642840) — src/lean/BinaryTrinomialsCert.lean#L34-L38

import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY

open BinaryTrinomials

theorem BinaryTrinomials.T01_degree_divisibility_exact (k : Nat) : 3 * m_deg k = pow4 k + 2 := by sorry
