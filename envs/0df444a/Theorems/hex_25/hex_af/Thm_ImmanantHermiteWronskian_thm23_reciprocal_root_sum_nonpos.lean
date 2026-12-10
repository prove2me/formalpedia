-- Prove2me | Theorems.hex_25.hex_af.Thm_ImmanantHermiteWronskian_thm23_reciprocal_root_sum_nonpos
-- name    : ImmanantHermiteWronskian.thm23_reciprocal_root_sum_nonpos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:31:07.123751+00:00
-- url     : https://prove2.me/theorems/25af3093-1fee-504a-8af1-18dc1ede15e8
-- title:
--   Thm23 reciprocal root sum nonpos: Universal reciprocal root-sum obstruction (Theorem 1(c)):
-- statement:
--   Universal reciprocal root-sum obstruction (Theorem 1(c)):
--       if `b0 >= a0`, then `(a0 - b0) <= 0` while `2r + 1 > 0`, contradicting `sum 1/t_j > 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ImmanantHermiteWronskian.thm23_reciprocal_root_sum_nonpos` from `src/ImmanantHermiteWronskian.lean` (`ARR-2026-0XJ6EWWNAA8279GG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Immanant-Hermite Wronskian Duality, Weighted Calogero-Moser Convexity, and All-Weight Obstructions for Signed Immanant Matching Polynomials", AIRR.SCIENCE record ARR-2026-0XJ6EWWNAA8279GG, https://airr.science/papers/ARR-2026-0XJ6EWWNAA8279GG/ — src/ImmanantHermiteWronskian.lean#L399-L403

import Definitions.hex_2c.hex_71.Def_ImmanantHermiteWronskian_8279GG

open ImmanantHermiteWronskian

theorem ImmanantHermiteWronskian.thm23_reciprocal_root_sum_nonpos (a0 b0 r : Nat) (hba : a0 ≤ b0) :
    (a0 : Int) - (b0 : Int) ≤ 0 ∧ 0 < 2 * r + 1 := by sorry
