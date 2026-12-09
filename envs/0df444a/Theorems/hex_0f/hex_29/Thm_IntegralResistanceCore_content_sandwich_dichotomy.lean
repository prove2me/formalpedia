-- Prove2me | Theorems.hex_0f.hex_29.Thm_IntegralResistanceCore_content_sandwich_dichotomy
-- name    : IntegralResistanceCore.content_sandwich_dichotomy
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T09:10:26.733054+00:00
-- url     : https://prove2.me/theorems/0f29bc1b-1cdf-574a-b9d4-42d120457217
-- title:
--   Content sandwich dichotomy: 1. Universal content-sandwich divisibility: if c | s1 and s1 | 2 * c with c > 0,
-- statement:
--   1. Universal content-sandwich divisibility: if c | s1 and s1 | 2 * c with c > 0,
--       then s1 = c or s1 = 2 * c.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `IntegralResistanceCore.content_sandwich_dichotomy` from `src/lean/IntegralResistanceMatrixCore.lean` (`ARR-2026-345T4SPZAQ8ECBJF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral 2-Forest Resistance Matrices: Adjugate-Laplacian Gromov Congruence, Critical-Group Interlacing Duality, Exact F2-Rank {0, 2} Parity Dichotomy", AIRR.SCIENCE record ARR-2026-345T4SPZAQ8ECBJF, https://airr.science/papers/ARR-2026-345T4SPZAQ8ECBJF/ â€” src/lean/IntegralResistanceMatrixCore.lean#L14-L42

import Definitions.hex_b7.hex_c8.Def_IntegralResistanceMatrixCore_8ECBJF

open IntegralResistanceCore

theorem IntegralResistanceCore.content_sandwich_dichotomy (c s1 : Nat) (hc : 0 < c)
    (h1 : c ∣ s1) (h2 : s1 ∣ 2 * c) :
    s1 = c ∨ s1 = 2 * c := by sorry
