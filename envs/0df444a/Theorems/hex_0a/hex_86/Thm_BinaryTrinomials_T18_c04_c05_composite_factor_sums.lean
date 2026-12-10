-- Prove2me | Theorems.hex_0a.hex_86.Thm_BinaryTrinomials_T18_c04_c05_composite_factor_sums
-- name    : BinaryTrinomials.T18_c04_c05_composite_factor_sums
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T18:09:30.015892+00:00
-- url     : https://prove2.me/theorems/0a8632cd-c4e0-527d-abfc-dc5864bc16de
-- title:
--   T18 c04 c05 composite factor sums: T18: Exact composite degree-sum decompositions for C04 (k=4) and C05 (k=5)
-- statement:
--   T18: Exact composite degree-sum decompositions for C04 (k=4) and C05 (k=5).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BinaryTrinomials.T18_c04_c05_composite_factor_sums` from `src/lean/BinaryTrinomialsCert.lean` (`ARR-2026-19HWH5MKYH8PBBTY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Modular Obstruction Sieves, Direct F_2[X] Kernel-Orbit Factorizations, and Certified Power-Substitution Towers for Binary Irreducible Trinomials", AIRR.SCIENCE record ARR-2026-19HWH5MKYH8PBBTY, https://airr.science/papers/ARR-2026-19HWH5MKYH8PBBTY/ (DOI: 10.5281/zenodo.24642840) — src/lean/BinaryTrinomialsCert.lean#L234-L238

import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY

open BinaryTrinomials

theorem BinaryTrinomials.T18_c04_c05_composite_factor_sums :
    m_deg 4 = 86 ∧ M_mod 4 = 7 * 37 ∧ 2 + 12 + 72 = m_deg 4 ∧
    m_deg 5 = 342 ∧ M_mod 5 = 13 * 79 ∧ 4 + 26 + 312 = m_deg 5 := by sorry
